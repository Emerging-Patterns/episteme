/* What f2pass.cu asks of a card, done by the processor: this header stands
   where cuda_runtime.h, cuda_fp16.h and cublas_v2.h do in the library that
   needs no card (processor.py puts it there and turns each kernel's launch
   into a call of launch() below; f2pass.cu is written for the card alone and
   says nothing of this).

   A kernel's blocks are shared among OpenMP's threads and a block's threads
   run one after another. Where they wait for each other (a sum over the
   block, __syncthreads) each is a fiber, a stack of its own that is left at
   the wait for the next one's and taken up again when all have come to it.
   Device memory is memory, a copy a copy, a stream is done when it is asked
   to be. The products (gemm) are AVX2 and FMA, their halves widened by F16C:
   x86-64 with those three, which cublasCreate looks for. */
#pragma once
#if !defined(__x86_64__) || !defined(__AVX2__) || !defined(__FMA__) || !defined(__F16C__)
#error "the F2 reader without a card is written for x86-64 with AVX2, FMA and F16C (-mavx2 -mfma -mf16c)"
#endif
#include <immintrin.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <algorithm>

#define __host__
#define __device__
#define __forceinline__ inline __attribute__((always_inline))
#define __shared__ static thread_local

struct dim3 {
    unsigned x, y, z;
    dim3(size_t x = 1, size_t y = 1, size_t z = 1) : x(x), y(y), z(z) {}
};

/* memory an OpenMP thread keeps from one call to the next, and gives back when it ends: a server that answers every
   question on a thread of its own has a new team for each */
struct Kept {
    char *p = nullptr;
    size_t room = 0;
    char *of(size_t bytes) {
        if (room < bytes) free(p), p = (char *)aligned_alloc(64, room = (bytes + 63) & ~(size_t)63);
        return p;
    }
    ~Kept() { free(p); }
};

// ---------------------------------------------------------------- a call that gives way

/* A shard's first reading takes the processor half a minute, and a question that comes meanwhile must not wait for it;
   nor must one wait for a pass of its own that the machine has no time for. A thread names a number to watch and a time
   (f2_yield, CLOCK_MONOTONIC's seconds), and from then on its calls are left at the next kernel or product once that is
   not 0 or that time has come: they fail, whatever they had made is given back, and may be made again */
struct GaveWay {};
static thread_local const int *WATCHED = nullptr;
static thread_local double UNTIL = INFINITY;
extern "C" void f2_yield(const int *busy, double until) { WATCHED = busy, UNTIL = until; }
static __forceinline__ void go_on() {
    if ((!WATCHED && UNTIL == INFINITY) || omp_in_parallel()) return;
    timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    if (now.tv_sec + now.tv_nsec * 1e-9 > UNTIL || (WATCHED && __atomic_load_n(WATCHED, __ATOMIC_RELAXED))) throw GaveWay();
}
template <class F> static bool tried(F &call) {
    try {
        return call();
    } catch (GaveWay) {
        return false;
    }
}

// ---------------------------------------------------------------- a block's threads

/* leaves the stack in hand, its place kept at from, for the one at to. A
   jump and not a return: the return would go where another stack was called
   from, and be mispredicted every time */
extern "C" void f2_switch(void **from, void *to);
asm(R"(.text
.p2align 4
.type f2_switch,@function
f2_switch:
    push %rbp
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    mov %rsp,(%rdi)
    mov %rsi,%rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    pop %rbp
    pop %rcx
    jmp *%rcx
.size f2_switch,.-f2_switch
)");

/* the block an OpenMP thread is in, when its threads wait for each other */
struct Block {
    enum { MOST = 256, STACK = 8192 };  // threads a block, and a thread's stack: the kernels' frames are small, and a signal's fits above them
    unsigned me, threads, left;         // the thread that runs, how many there are, how many are not done
    void *at[MOST], *back;              // where each stands (none: done), and where launch() does
    float say[MOST], all;               // what each brought to a sum, and what it came to
    uint8_t *bytes;                     // the block's shared memory, where a launch gives its size
};
static thread_local Block BLOCK;

/* the same two for a function that a kernel whose threads wait calls: a kernel itself is given them */
static const struct {
    struct {
        operator unsigned() const { return BLOCK.me; }
    } x;
} threadIdx{};
static const struct {
    struct {
        operator unsigned() const { return BLOCK.threads; }
    } x;
} blockDim{};

/* to the next thread that is not done, in order: a wait is over when it is this one's turn again */
static inline void turn(Block &b, void **from) {
    do b.me = b.me + 1 < b.threads ? b.me + 1 : 0;
    while (!b.at[b.me]);
    f2_switch(from, b.at[b.me]);
}

static __forceinline__ void __syncthreads() {
    Block &b = BLOCK;
    if (b.left > 1) turn(b, &b.at[b.me]);
}

/* a sum and a maximum over a block's threads. f2pass.cu's own go through its warps, a wait a step; here a thread
   leaves its number and waits once, and the first to be back adds them up */
template <bool SUM> static __forceinline__ float over(float v) {
    Block &b = BLOCK;
    const unsigned me = b.me;
    b.say[me] = v;
    __syncthreads();
    if (me == 0) {
        float a = b.say[0];
        for (unsigned i = 1; i < b.threads; i++) a = SUM ? a + b.say[i] : std::max(a, b.say[i]);
        b.all = a;
    }
    return b.all;
}
static __forceinline__ float bsum(float v, float *) { return over<true>(v); }
static __forceinline__ float bmax(float v, float *) { return over<false>(v); }

/* f run for every thread of a block, each on its own stack */
template <class F> static void fibers(unsigned threads, F &f) {
    Block &b = BLOCK;
    static thread_local Kept kept;
    char *stacks = kept.of((size_t)Block::MOST * Block::STACK);
    static thread_local F *run;
    run = &f, b.threads = b.left = threads;
    void (*body)() = [] {
        (*run)(BLOCK.me);
        Block &b = BLOCK;
        void *none;
        b.at[b.me] = nullptr;
        if (--b.left == 0) f2_switch(&none, b.back);
        turn(b, &none);
    };
    for (unsigned i = 0; i < threads; i++) {
        // the tops lie at another place of their pages each: all at one, they would take each other's place in the cache
        void **top = (void **)(stacks + (size_t)(i + 1) * Block::STACK - 64 - i * 5 % 32 * 64);
        *--top = nullptr;  // where a call would have left its return address, so that the stack is aligned as after one
        *--top = (void *)body;
        b.at[i] = top - 6;
    }
    b.me = 0;
    f2_switch(&b.back, b.at[0]);
}

/* a kernel's launch: f(block, thread) for every thread of every block of
   grid; waits: its threads wait for each other; shared: the bytes of shared
   memory it is launched with */
template <bool waits, class F> static void launch(dim3 grid, dim3 dim, size_t shared, F f) {
    go_on();
    const long blocks = (long)grid.x * grid.y * grid.z, each = std::max(1L, std::min(64L, blocks / (8L * omp_get_max_threads())));
#pragma omp parallel for schedule(dynamic, each) if (blocks > 1)
    for (long i = 0; i < blocks; i++) {
        const dim3 block(i % grid.x, i / grid.x % grid.y, i / grid.x / grid.y);
        if (waits) {
            static thread_local Kept kept;
            BLOCK.bytes = (uint8_t *)kept.of(shared);
            auto one = [&](unsigned t) { f(block, dim3(t, 0, 0)); };
            fibers(dim.x, one);
        } else {
#pragma GCC ivdep
            for (unsigned t = 0; t < dim.x; t++) f(block, dim3(t, 0, 0));
        }
    }
}

// ---------------------------------------------------------------- numbers

struct __half {
    uint16_t x;
};
static __forceinline__ float __half2float(__half h) { return _cvtsh_ss(h.x); }
static __forceinline__ __half __float2half(float f) { return {_cvtss_sh(f, _MM_FROUND_TO_NEAREST_INT)}; }
static __forceinline__ __half __ushort_as_half(uint16_t u) { return {u}; }
static __forceinline__ uint16_t __half_as_ushort(__half h) { return h.x; }
static __forceinline__ uint32_t __float_as_uint(float f) {
    uint32_t u;
    memcpy(&u, &f, 4);
    return u;
}
static __forceinline__ float __fmul_rn(float a, float b) { return a * b; }
static __forceinline__ float __fadd_rn(float a, float b) { return a + b; }
#define rsqrtf(x) (1.f / sqrtf(x))  // a macro: glibc has a function of the name since C23
static __forceinline__ int atomicAdd(int *p, int v) { return __atomic_fetch_add(p, v, __ATOMIC_RELAXED); }
struct uint2 {
    uint32_t x, y;
};
static __forceinline__ uint2 make_uint2(uint32_t x, uint32_t y) { return {x, y}; }

// ---------------------------------------------------------------- a state's rows from its bins

/* unpack() has the card make a state's coefficients of its bins (coef_k) and
   its rows of those (a product, in halves). Here the first only notes the
   bins, and the second does both, some tokens at a time and in whole
   numbers: a coefficient is an odd number of half steps, at most 255, and
   the book's numbers times the half steps are held in 16 bits, over a scale
   for each place of a row. vpmaddwd multiplies sixteen of them and adds
   them by twos where an FMA does eight floats, and Zen 3 starts two of
   either a cycle (Agner Fog's instruction tables): half the time, and
   nearer to what the book says than sums of halves are */
struct Bins {
    /* eight coefficients: their bins lie in nine bytes at most, two bytes a bin, which one shuffle gives out: half a
       cycle on Zen 3, where a gather of eight takes nine */
    struct Eight {
        __m256i from, shift, mask, odd;
        size_t lo;
    };
    enum { MOST = 1536, STEP = MOST + 16 };  // coefficients, and from one token's to the next's
    const void *C = nullptr;                 // where the coefficients would be: what tells the product
    const uint8_t *joint;
    int bytes, K;
    Eight eight[MOST / 8];
    float half[MOST];  // half a step

    /* a token's coefficients in half steps */
    __forceinline__ void read(size_t t, int16_t *to) const {
        uint8_t token[MOST + 16];
        memcpy(token, joint + t * bytes, bytes);
        memset(token + bytes, 0, 16);
        for (int i = 0; i < K; i += 16) {
            __m256i v[2];
            for (int j = 0; j < 2; j++) {
                const Eight &e = eight[std::min(i / 8 + j, (K - 1) / 8)];
                v[j] = _mm256_shuffle_epi8(_mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)(token + e.lo))), e.from);
                v[j] = _mm256_sub_epi32(_mm256_and_si256(_mm256_srlv_epi32(_mm256_slli_epi32(v[j], 1), e.shift), e.mask), e.odd);
            }
            _mm256_storeu_si256((__m256i *)(to + i), _mm256_permute4x64_epi64(_mm256_packs_epi32(v[0], v[1]), 0xd8));
        }
        for (int k = K; k < K + 16; k++) to[k] = 0;  // the last pair's other one, when they are odd
    }
};
static Bins BINS;

template <class Bin> static void coef_k(dim3, const uint8_t *joint, int bytes, const Bin *bin, int K, const __half *C) {
    if (K > Bins::MOST) abort();  // a row has 1,536 places, so no book has more
    BINS.C = C, BINS.joint = joint, BINS.bytes = bytes, BINS.K = K;
    for (int i = 0; i < K; i += 8) {
        alignas(32) int from[8], shift[8] = {}, mask[8] = {}, odd[8] = {};
        for (int j = 0; j < 8; j++) {
            from[j] = -1;  // nothing: past the last coefficient
            if (i + j >= K) continue;
            const Bin &b = bin[i + j];
            const uint8_t two[4] = {(uint8_t)(b.lo - bin[i].lo), (uint8_t)(b.lo - bin[i].lo + 1), 0x80, 0x80};
            memcpy(from + j, two, 4);
            shift[j] = b.shift, mask[j] = b.mask2, odd[j] = b.odd, BINS.half[i + j] = __half2float(b.halfstep);
        }
        auto load = [](const int *p) { return _mm256_load_si256((const __m256i *)p); };
        BINS.eight[i / 8] = {load(from), load(shift), load(mask), load(odd), (size_t)bin[i].lo};
    }
}

/* the book in 16 bits, sixteen places of a row at a time: [places / 16][pairs of coefficients][16][2] */
struct Book {
    const void *of = nullptr;  // the book in halves it was made of
    int16_t *w = nullptr;
    float scale[1536];

    void make(const __half *back, int K) {
        const size_t pairs = (K + 1) / 2;
        free(w), w = (int16_t *)aligned_alloc(64, 1536 * pairs * 4);
#pragma omp parallel for schedule(dynamic, 16)
        for (int p = 0; p < 1536; p++) {
            float most = 1e-20f;
            for (int k = 0; k < K; k++) most = std::max(most, fabsf(__half2float(back[(size_t)k * 1536 + p]) * BINS.half[k]));
            scale[p] = most / 32767;
            for (size_t k = 0; k < pairs * 2; k++)
                w[p / 16 * pairs * 32 + k / 2 * 32 + p % 16 * 2 + k % 2] = (int)k < K ? (int16_t)lrintf(__half2float(back[k * 1536 + p]) * BINS.half[k] / scale[p]) : 0;
        }
        of = back;
    }
};
static Book BOOK;

/* sixteen places of R tokens' rows, b their coefficients */
template <int R> static __forceinline__ void places(size_t pairs, const int16_t *w, const int16_t *b, const float *scale, __half *y) {
    typedef int two __attribute__((may_alias));
    __m256i lo[R], hi[R];
#pragma GCC unroll 6
    for (int r = 0; r < R; r++) lo[r] = hi[r] = _mm256_setzero_si256();
    for (size_t i = 0; i < pairs; i++) {
        const __m256i u = _mm256_load_si256((const __m256i *)(w + i * 32)), v = _mm256_load_si256((const __m256i *)(w + i * 32 + 16));
#pragma GCC unroll 6
        for (int r = 0; r < R; r++) {
            // one row after another: with all six rows' factors loaded first, as GCC has it, the sums have no registers left
            __m256i x;
            asm volatile("vpbroadcastd %1, %0" : "=x"(x) : "m"(*(const two *)(b + r * Bins::STEP + i * 2)));
            __m256i l = _mm256_add_epi32(lo[r], _mm256_madd_epi16(x, u)), h = _mm256_add_epi32(hi[r], _mm256_madd_epi16(x, v));
            asm volatile("" : "+x"(l), "+x"(h));
            lo[r] = l, hi[r] = h;
        }
    }
    auto put = [](__m256i sum, const float *scale, __half *y) {
        _mm_storeu_si128((__m128i *)y, _mm256_cvtps_ph(_mm256_mul_ps(_mm256_cvtepi32_ps(sum), _mm256_loadu_ps(scale)), _MM_FROUND_TO_NEAREST_INT));
    };
#pragma GCC unroll 6
    for (int r = 0; r < R; r++) put(lo[r], scale, y + r * 1536), put(hi[r], scale + 8, y + r * 1536 + 8);
}

static void booked(long T, const __half *back, __half *y) {
    go_on();
    if (BOOK.of != back) BOOK.make(back, BINS.K);
    enum { EACH = 48 };  // tokens at a time
    const size_t pairs = (BINS.K + 1) / 2;
#pragma omp parallel for schedule(dynamic)
    for (long t = 0; t < T; t += EACH) {
        alignas(32) int16_t b[EACH * Bins::STEP];
        const int n = std::min((long)EACH, T - t);
        for (int i = 0; i < n; i++) BINS.read(t + i, b + i * Bins::STEP);
        for (int p = 0; p < 1536; p += 16) {
            const int16_t *w = BOOK.w + p * pairs * 2;
            int i = 0;
            for (; i + 6 <= n; i += 6) places<6>(pairs, w, b + i * Bins::STEP, BOOK.scale + p, y + (t + i) * 1536 + p);
            for (; i < n; i++) places<1>(pairs, w, b + i * Bins::STEP, BOOK.scale + p, y + (t + i) * 1536 + p);
        }
    }
    BINS.C = nullptr;
}

/* eight places at a time and to the same bits */
static void rows_k(dim3, __half *y, const __half *mean, const __half *rms, const float *cos, const float *sin, int T) {
    auto half = [](__m256 x) { return _mm256_cvtps_ph(x, _MM_FROUND_TO_NEAREST_INT); };
    auto rounded = [&](__m256 x) { return _mm256_cvtph_ps(half(x)); };
#pragma omp parallel for schedule(dynamic, 64)
    for (long t = 0; t < T; t++)
        for (int col = 0; col < 1536; col += 8) {
            const int blk = col >> 8, c = col & 255;
            const bool key = blk != 2 && blk != 3;
            if (key && c >= 32 && c < 64) continue;  // written with its pair
            __half *row = y + t * 1536 + col;
            auto less = [&](int at) { return rounded(_mm256_add_ps(_mm256_cvtph_ps(_mm_loadu_si128((__m128i *)(row + at))), _mm256_cvtph_ps(_mm_loadu_si128((__m128i *)(mean + col + at))))); };
            auto put = [&](int at, __m256 x) { _mm_storeu_si128((__m128i *)(row + at), half(x)); };
            auto turn = [&](__m256 x, const float *angle) { return rounded(_mm256_mul_ps(x, rounded(_mm256_loadu_ps(angle + t * 64)))); };
            const __m256 a = less(0);
            if (key && c < 32) {
                const __m256 b = less(32);
                put(0, _mm256_sub_ps(turn(a, cos + c), turn(b, sin + c))), put(32, _mm256_add_ps(turn(b, cos + c + 32), turn(a, sin + c + 32)));
            } else
                put(0, key ? a : _mm256_mul_ps(a, _mm256_set1_ps(__half2float(rms[blk == 2 ? t : T + t]))));
        }
}

// ---------------------------------------------------------------- memory, streams

typedef int cudaError_t;
typedef void *cudaStream_t, *cudaEvent_t;
enum { cudaSuccess = 0, cudaErrorMemoryAllocation = 2 };
enum { cudaMemcpyHostToDevice, cudaMemcpyDeviceToHost, cudaMemcpyDeviceToDevice, cudaHostAllocDefault, cudaStreamNonBlocking };
static inline cudaError_t cudaMalloc(void **p, size_t bytes) {
    return (*p = aligned_alloc(64, (bytes + 63) & ~(size_t)63)) ? cudaSuccess : cudaErrorMemoryAllocation;
}
static inline cudaError_t cudaHostAlloc(void **p, size_t bytes, int) { return cudaMalloc(p, bytes); }
static inline cudaError_t cudaFree(void *p) {
    if (p == BOOK.of) BOOK.of = nullptr;  // another may come to lie there
    return free(p), cudaSuccess;
}
static inline cudaError_t cudaMemcpy(void *to, const void *from, size_t bytes, int) { return memcpy(to, from, bytes), cudaSuccess; }
static inline cudaError_t cudaMemcpyAsync(void *to, const void *from, size_t bytes, int, cudaStream_t = nullptr) { return memcpy(to, from, bytes), cudaSuccess; }
static inline cudaError_t cudaMemset(void *p, int v, size_t bytes) { return memset(p, v, bytes), cudaSuccess; }
static inline cudaError_t cudaMemsetAsync(void *p, int v, size_t bytes, cudaStream_t = nullptr) { return memset(p, v, bytes), cudaSuccess; }
static inline cudaError_t cudaGetLastError() { return cudaSuccess; }
static inline const char *cudaGetErrorString(cudaError_t) { return "out of memory"; }
static inline cudaError_t cudaDeviceSynchronize() { return cudaSuccess; }
static inline cudaError_t cudaStreamCreateWithFlags(cudaStream_t *s, int) { return *s = s, cudaSuccess; }
static inline cudaError_t cudaStreamSynchronize(cudaStream_t) { return cudaSuccess; }
static inline cudaError_t cudaEventCreate(cudaEvent_t *e) { return *e = e, cudaSuccess; }
static inline cudaError_t cudaEventRecord(cudaEvent_t, cudaStream_t = nullptr) { return cudaSuccess; }
static inline cudaError_t cudaEventSynchronize(cudaEvent_t) { return cudaSuccess; }
static inline cudaError_t cudaEventDestroy(cudaEvent_t) { return cudaSuccess; }

// ---------------------------------------------------------------- products

typedef void *cublasHandle_t;
typedef int cublasStatus_t;
enum { CUBLAS_STATUS_SUCCESS = 0, CUBLAS_STATUS_ALLOC_FAILED = 3, CUBLAS_STATUS_ARCH_MISMATCH = 8 };
enum cublasOperation_t { CUBLAS_OP_N, CUBLAS_OP_T };
enum cudaDataType { CUDA_R_32F, CUDA_R_16F, CUDA_R_16BF };
enum cublasComputeType_t { CUBLAS_COMPUTE_16F, CUBLAS_COMPUTE_32F };
enum { CUBLAS_GEMM_DEFAULT };
static inline cublasStatus_t cublasCreate(cublasHandle_t *h) {
    *h = h;
    if (__builtin_cpu_supports("avx2") && __builtin_cpu_supports("fma") && __builtin_cpu_supports("f16c")) return CUBLAS_STATUS_SUCCESS;
    fprintf(stderr, "f2pass: this processor has no AVX2, FMA or F16C, which reading without a card is written for\n");
    return CUBLAS_STATUS_ARCH_MISMATCH;
}

/* a matrix of any of the three types, by column as cuBLAS has them: its numbers from (row, col) on, n down the column, as floats and back */
struct Table {
    char *p;
    cudaDataType type;
    size_t lead;
    char *at(size_t row, size_t col) const { return p + (col * lead + row) * (type == CUDA_R_32F ? 4 : 2); }
};
static __forceinline__ __m256 eight(const char *p, cudaDataType type) {
    if (type == CUDA_R_32F) return _mm256_loadu_ps((const float *)p);
    const __m128i h = _mm_loadu_si128((const __m128i *)p);
    return type == CUDA_R_16F ? _mm256_cvtph_ps(h) : _mm256_castsi256_ps(_mm256_slli_epi32(_mm256_cvtepu16_epi32(h), 16));
}
static void get(const char *p, cudaDataType type, int n, float *to) {
    const int wide = type == CUDA_R_32F ? 4 : 2;
    int i = 0;
    for (; i + 8 <= n; i += 8) _mm256_storeu_ps(to + i, eight(p + i * wide, type));
    if (i == n) return;
    char end[32] = {};
    float last[8];
    memcpy(end, p + i * wide, (n - i) * wide);
    _mm256_storeu_ps(last, eight(end, type));
    memcpy(to + i, last, (n - i) * 4);
}
static __forceinline__ __m128i eight(__m256 v, cudaDataType type) {
    if (type == CUDA_R_16F) return _mm256_cvtps_ph(v, _MM_FROUND_TO_NEAREST_INT);
    // to nearest, ties to even, as f2pass.cu's f2bf
    const __m256i u = _mm256_castps_si256(v), odd = _mm256_and_si256(_mm256_srli_epi32(u, 16), _mm256_set1_epi32(1));
    const __m256i r = _mm256_srli_epi32(_mm256_add_epi32(u, _mm256_add_epi32(odd, _mm256_set1_epi32(0x7fff))), 16);
    return _mm_packus_epi32(_mm256_castsi256_si128(r), _mm256_extracti128_si256(r, 1));
}
static void put(const float *from, int n, cudaDataType type, char *p) {
    if (type == CUDA_R_32F) {
        memcpy(p, from, n * 4);
        return;
    }
    int i = 0;
    for (; i + 8 <= n; i += 8) _mm_storeu_si128((__m128i *)(p + i * 2), eight(_mm256_loadu_ps(from + i), type));
    if (i == n) return;
    float end[8] = {};
    memcpy(end, from + i, (n - i) * 4);
    const __m128i last = eight(_mm256_loadu_ps(end), type);
    memcpy(p + i * 2, &last, (n - i) * 2);
}

/* eight rows of eight floats turned over their diagonal, to every other eight of to */
static __forceinline__ void turned(__m256 r[8], float *to) {
    __m256 a[8], b[8];
    for (int i = 0; i < 8; i += 2) a[i] = _mm256_unpacklo_ps(r[i], r[i + 1]), a[i + 1] = _mm256_unpackhi_ps(r[i], r[i + 1]);
    for (int i = 0; i < 8; i += 4)
        for (int j = 0; j < 2; j++) {
            b[i + 2 * j] = _mm256_shuffle_ps(a[i + j], a[i + j + 2], _MM_SHUFFLE(1, 0, 1, 0));
            b[i + 2 * j + 1] = _mm256_shuffle_ps(a[i + j], a[i + j + 2], _MM_SHUFFLE(3, 2, 3, 2));
        }
    for (int i = 0; i < 4; i++) {
        _mm256_store_ps(to + i * 16, _mm256_permute2f128_ps(b[i], b[i + 4], 0x20));
        _mm256_store_ps(to + (i + 4) * 16, _mm256_permute2f128_ps(b[i], b[i + 4], 0x31));
    }
}

/* sixteen rows of A (op A's, from row on; rows of them exist) in columns k0 to k0 + k, a column after another: what rows() reads */
static void panel(const Table &A, bool turn, long row, int rows, long k0, int k, float *to) {
    if (!turn) {
        for (int i = 0; i < k; i++) {
            if (rows < 16) memset(to + i * 16, 0, 64);
            get(A.at(row, k0 + i), A.type, rows, to + i * 16);
        }
        return;
    }
    const int wide = A.type == CUDA_R_32F ? 4 : 2;
    for (int half = 0; half < 2; half++) {
        const int have = std::max(0, std::min(8, rows - half * 8));
        const char *r[8];
        for (int j = 0; j < have; j++) r[j] = A.at(k0, row + half * 8 + j);
        for (int i = 0; i < k; i += 8) {
            __m256 v[8];
            for (int j = 0; j < 8; j++) {
                v[j] = _mm256_setzero_ps();
                if (j >= have) continue;
                if (i + 8 <= k)
                    v[j] = eight(r[j] + i * wide, A.type);
                else {
                    float end[8] = {};
                    get(r[j] + i * wide, A.type, k - i, end);
                    v[j] = _mm256_loadu_ps(end);
                }
            }
            turned(v, to + i * 16 + half * 8);
        }
    }
}

/* R rows of the result, sixteen numbers each, and what k columns of a panel a add to them, b [R][KC] their factors */
enum { KC = 256, NB = 192 };
template <int R> static __forceinline__ void rows(int k, const float *a, const float *b, float *c, size_t step) {
    __m256 lo[R], hi[R];
#pragma GCC unroll 6
    for (int r = 0; r < R; r++) lo[r] = _mm256_loadu_ps(c + r * step), hi[r] = _mm256_loadu_ps(c + r * step + 8);
    for (int i = 0; i < k; i++) {
        const __m256 x = _mm256_load_ps(a + i * 16), y = _mm256_load_ps(a + i * 16 + 8);
#pragma GCC unroll 6
        for (int r = 0; r < R; r++) {
            const __m256 f = _mm256_broadcast_ss(b + r * KC + i);
            lo[r] = _mm256_fmadd_ps(f, x, lo[r]), hi[r] = _mm256_fmadd_ps(f, y, hi[r]);
        }
    }
#pragma GCC unroll 6
    for (int r = 0; r < R; r++) _mm256_storeu_ps(c + r * step, lo[r]), _mm256_storeu_ps(c + r * step + 8, hi[r]);
}

/* C = op A times op B, plus beta C: m by n, over k. The work is cut into
   pieces of the result, each made whole by one thread: NB columns at most
   and so many rows that there are a few pieces a thread. In a piece the
   factors are widened a stretch of KC at a time, those of A sixteen rows at
   once (16 kB, what the first cache holds beside the rest), and every column
   takes what they add before the next sixteen */
static void gemm(cublasOperation_t opA, cublasOperation_t opB, long m, long n, long k, const Table &A, const Table &B, float beta, const Table &C) {
    go_on();
    const bool alone = omp_in_parallel() || (double)m * n * k < 1e6;
    const long across = (n + NB - 1) / NB, down = alone ? 1 : std::max(1L, 4L * omp_get_max_threads() / across);
    const long rows_ = std::max(16L, ((m + down - 1) / down + 15) & ~15L), pieces = (m + rows_ - 1) / rows_;
#pragma omp parallel for collapse(2) schedule(dynamic) if (!alone)
    for (long piece = 0; piece < pieces; piece++)
        for (long col = 0; col < across; col++) {
            static thread_local Kept kept;
            const long r0 = piece * rows_, c0 = col * NB, rs = std::min(rows_, m - r0);
            const int cs = std::min((long)NB, n - c0);
            float *a = (float *)kept.of(((size_t)16 * KC + NB * KC + NB * (size_t)rows_) * 4), *b = a + 16 * KC, *c = b + NB * KC;
            if (beta == 0)
                memset(c, 0, cs * rows_ * 4);
            else
                for (int j = 0; j < cs; j++) {
                    get(C.at(r0, c0 + j), C.type, rs, c + j * rows_);
                    for (long i = 0; i < rs; i++) c[j * rows_ + i] *= beta;
                }
            for (long k0 = 0; k0 < k; k0 += KC) {
                const int ks = std::min((long)KC, k - k0);
                for (int j = 0; j < cs; j++)
                    if (opB == CUBLAS_OP_N)
                        get(B.at(k0, c0 + j), B.type, ks, b + j * KC);
                    else
                        for (int i = 0; i < ks; i++) get(B.at(c0 + j, k0 + i), B.type, 1, b + j * KC + i);
                for (long r = 0; r < rs; r += 16) {
                    panel(A, opA == CUBLAS_OP_T, r0 + r, std::min(16L, rs - r), k0, ks, a);
                    int j = 0;
                    for (; j + 6 <= cs; j += 6) rows<6>(ks, a, b + j * KC, c + j * rows_ + r, rows_);
                    for (; j < cs; j++) rows<1>(ks, a, b + j * KC, c + j * rows_ + r, rows_);
                }
            }
            for (int j = 0; j < cs; j++) put(c + j * rows_, rs, C.type, C.at(r0, c0 + j));
        }
}

/* cuBLAS's calls that f2pass.cu makes. Every alpha is one */
static inline cublasStatus_t cublasGemmEx(cublasHandle_t, cublasOperation_t opA, cublasOperation_t opB, int m, int n, int k, const void *, const void *A,
                                          cudaDataType ta, long lda, const void *B, cudaDataType tb, long ldb, const void *beta, void *C, cudaDataType tc, long ldc,
                                          cublasComputeType_t sums, int) {
    if (B == BINS.C) return booked(n, (const __half *)A, (__half *)C), CUBLAS_STATUS_SUCCESS;  // the rows [n][m] from the bins that were noted
    const float keep = sums == CUBLAS_COMPUTE_16F ? __half2float(*(const __half *)beta) : *(const float *)beta;
    gemm(opA, opB, m, n, k, {(char *)A, ta, (size_t)lda}, {(char *)B, tb, (size_t)ldb}, keep, {(char *)C, tc, (size_t)ldc});
    return CUBLAS_STATUS_SUCCESS;
}
static inline cublasStatus_t cublasGemmStridedBatchedEx(cublasHandle_t, cublasOperation_t opA, cublasOperation_t opB, int m, int n, int k, const void *, const void *A,
                                                        cudaDataType ta, long lda, long nextA, const void *B, cudaDataType tb, long ldb, long nextB, const float *beta,
                                                        void *C, cudaDataType tc, long ldc, long nextC, int batch, cublasComputeType_t, int) {
    const Table a{(char *)A, ta, (size_t)lda}, b{(char *)B, tb, (size_t)ldb}, c{(char *)C, tc, (size_t)ldc};
#pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < batch; i++) gemm(opA, opB, m, n, k, {a.at(i * nextA, 0), ta, a.lead}, {b.at(i * nextB, 0), tb, b.lead}, *beta, {c.at(i * nextC, 0), tc, c.lead});
    return CUBLAS_STATUS_SUCCESS;
}
static inline cublasStatus_t cublasSgemmStridedBatched(cublasHandle_t h, cublasOperation_t opA, cublasOperation_t opB, int m, int n, int k, const float *one,
                                                       const float *A, long lda, long nextA, const float *B, long ldb, long nextB, const float *beta, float *C, long ldc,
                                                       long nextC, int batch) {
    return cublasGemmStridedBatchedEx(h, opA, opB, m, n, k, one, A, CUDA_R_32F, lda, nextA, B, CUDA_R_32F, ldb, nextB, beta, C, CUDA_R_32F, ldc, nextC, batch,
                                      CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT);
}
static inline cublasStatus_t cublasSgemm(cublasHandle_t h, cublasOperation_t opA, cublasOperation_t opB, int m, int n, int k, const float *one, const float *A,
                                         long lda, const float *B, long ldb, const float *beta, float *C, long ldc) {
    return cublasGemmEx(h, opA, opB, m, n, k, one, A, CUDA_R_32F, lda, B, CUDA_R_32F, ldb, beta, C, CUDA_R_32F, ldc, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT);
}
