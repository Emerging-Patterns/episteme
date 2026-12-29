/* The F2 reader's model and its states, as one program of its own kernels.

   It runs layers 0..11 of Qwen3.5-0.8B three ways: over a shard's prompt
   when the shard is read for the first time (prefill), over questions'
   tails against shards already read (the pass), and it packs what a shard
   left into the bytes the reader keeps and unpacks them onto the device
   again, where it holds the unpacked states itself (model.py says what a
   state and a score are; f2pass.h a packed state's layout).

   The pass: the questions' tail tokens, laid end to end, run through layers
   0..11 of Qwen3.5-0.8B once a shard, each token reading its shard's state
   in place, and the attention heads 3 and 4 of layer 11 pay to each
   paragraph is summed (model.py says what a state and a score are).

   The dense products (the projections, the MLPs, layer 7's and layer 11's
   products with a shard's keys and values, the delta rule's products with
   a shard's recurrent states) are cuBLAS calls on the tensor cores.
   Everything between two products is one kernel: a norm with the residual
   sum before it, the convolution with its activation and the normalising
   of queries and keys, the delta rule's solve, the softmax of layer 7 with
   the values' scales laid on its weights. A kept state's int8 keys and
   values are cast to bf16 once a pass, the numbers as they are (their
   scales go on the queries and on the weights); a state scored in passing
   is multiplied where it lies, in the half precision it has.

   Arithmetic follows the model's own forward in PyTorch, which this pass
   replaced: where that holds a tensor in bf16 the value is rounded to bf16
   here too, so the two differ by the order of sums and not by precision (a
   few hundredths of a shard's largest score at the median, as the PyTorch
   pass differed from itself between two shapes of pass). The delta rule's
   factors are halves and its sums fp32.

   The unpacking (joint.py's decoding): a token's bytes to its coefficients,
   one product with the book's transform by cuBLAS, the keys' rotary
   channels turned forward and the values put back over their scales where
   the product left them, then either left as halves or made int8 over the
   scales model.int8 gives; the recurrent states from their low-rank parts.
   Every step rounds as PyTorch's half-precision arithmetic does, in its
   order, but for the product, whose sums are halves where joint.py's are
   floats (twice as fast on this card's tensor cores; a shard's scores move
   by about a hundredth of its largest at the median). */
#include "f2pass.h"
#include <cublas_v2.h>
#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <atomic>
#include <memory>
#include <mutex>
#include <string>
#include <vector>

/* A shard's state as a pass reads it, its tensors on the device.
   kind 0: layer 7's keys and values and layer 11's keys as int8, a scale a
   channel for keys and a scale a token for values (a kept state);
   kind 1: the same three in half precision, no scales (a state scored in
   passing). A tensor of two key-value heads is given as a pointer a head and
   the bytes from one token's row to the next. The recurrent states of a state
   coded by a book stay as its book keeps them, a low-rank product and a
   four-bit rest a layer (left, right, rest, scale: a third of the bytes), and
   the pass makes the matrices from them as it reads them; a state with no
   book has them as bf16 matrices (rec). */
typedef struct {
    int len;            /* the shard's tokens: the tail's positions start here */
    int kind;
    const void *k7[2], *v7[2], *k11[2];
    long k7_step, v7_step, k11_step;
    const float *k7_scale[2], *v7_scale[2], *k11_scale[2];
    const void *conv[12]; /* linear-attention layers: bf16 [6144, conv_len] */
    const void *rec[12];  /* bf16 [16, 128, 128], or none */
    const void *left[12], *right[12], *rest[12], *scale[12]; /* the low-rank parts, when rec is none (packed state's layout) */
    int rank;
    int conv_len;
    int spans;            /* paragraphs */
    const int *span;      /* host: [spans][2] token spans */
} F2State;

/* a packed state's parts on the device, and where its unpacking goes (unpack) */
typedef struct {
    int tokens, kept, exact;
    const void *joint;
    const int *at;
    const void *rows, *rms;
    const float *cos, *sin;
    void *y;
    void *k7, *v7, *k11;
    float *k7_scale, *v7_scale, *k11_scale;
} F2Packed;

/* where a prefill writes what a state is made of, on the device (prefill) */
typedef struct {
    int tokens;
    const int *ids;
    void *k7, *v7, *k11;
    void *conv[12];
    float *rec[12];
} F2Fill;

#define HID 1024    // hidden size
#define HD 256      // an attention head's width
#define NQ 8        // query heads
#define NG 2        // key-value heads
#define LH 16       // linear-attention heads
#define LD 128      // a linear-attention head's width
#define LQKV 6144   // q, k and v of a linear-attention layer
#define LIN 8224    // its whole input projection: q k v, z, b, a
#define MLP 3584
#define KS 4        // the convolution's kernel
#define CW (KS - 1)  // the convolution's inputs a state keeps: the last KS - 1, all the tail reads of them
#define LAYERS 12
#define ALONE 3
#define MID 7
#define TOP 11
#define MAXN 4096   // the most tail tokens a pass may hold
#define EPS 1e-6f
typedef uint16_t bf16;

// ---------------------------------------------------------------- bf16

static __host__ __device__ __forceinline__ float bf2f(bf16 h) {
    uint32_t u = (uint32_t)h << 16;
#ifdef __CUDA_ARCH__
    return __uint_as_float(u);
#else
    float x;
    memcpy(&x, &u, 4);
    return x;
#endif
}

static __host__ __device__ __forceinline__ bf16 f2bf(float x) {  // to nearest, ties to even
#ifdef __CUDA_ARCH__
    uint32_t u = __float_as_uint(x);
#else
    uint32_t u;
    memcpy(&u, &x, 4);
#endif
    u += 0x7fffu + ((u >> 16) & 1u);
    return (bf16)(u >> 16);
}

static __host__ __device__ __forceinline__ float rbf(float x) { return bf2f(f2bf(x)); }
static __device__ __forceinline__ float sigm(float x) { return 1.f / (1.f + expf(-x)); }
/* 16 bits that are a half or bf16: a half for a state scored in passing and
   what is multiplied with it, and for what the dense products take and give
   in a pass (x, lin, y, act, o: the kernels' H), so that those products sum
   in halves; bf16 for those of a prefill */
static __device__ __forceinline__ float w2f(bf16 w, bool half) { return half ? __half2float(__ushort_as_half(w)) : bf2f(w); }
static __device__ __forceinline__ bf16 f2w(float x, bool half) { return half ? __half_as_ushort(__float2half(x)) : f2bf(x); }

// a sum and a maximum over a block's threads (blocks are whole warps)
static __device__ __forceinline__ float bsum(float v, float *sh) {
    for (int o = 16; o > 0; o >>= 1) v += __shfl_down_sync(0xffffffffu, v, o);
    if ((threadIdx.x & 31) == 0) sh[threadIdx.x >> 5] = v;
    __syncthreads();
    float s = 0;
    for (int i = 0; i < (int)(blockDim.x >> 5); i++) s += sh[i];
    __syncthreads();
    return s;
}

static __device__ __forceinline__ float bmax(float v, float *sh) {
    for (int o = 16; o > 0; o >>= 1) v = fmaxf(v, __shfl_down_sync(0xffffffffu, v, o));
    if ((threadIdx.x & 31) == 0) sh[threadIdx.x >> 5] = v;
    __syncthreads();
    float s = -INFINITY;
    for (int i = 0; i < (int)(blockDim.x >> 5); i++) s = fmaxf(s, sh[i]);
    __syncthreads();
    return s;
}

// ---------------------------------------------------------------- kernels

/* a layer's norm of the hidden states, a block a token: h (the embeddings
   of the row for the first layer, else h with add summed in, written back)
   over its root mean square, times 1 + w */
__global__ void norm_k(bf16 *h, const bf16 *add, const bf16 *emb, int N, const float *w1, bf16 *x, bool H) {
    __shared__ float sh[8];
    size_t r = blockIdx.x;
    int t = threadIdx.x;
    float v[4], ss = 0;
    for (int e = 0; e < 4; e++) {
        int i = t * 4 + e;
        float hv = emb ? bf2f(emb[(r % N) * HID + i]) : bf2f(h[r * HID + i]);
        if (add) hv = rbf(hv + w2f(add[r * HID + i], H));
        if (emb || add) h[r * HID + i] = f2bf(hv);
        v[e] = hv;
        ss += hv * hv;
    }
    ss = bsum(ss, sh);
    float rs = rsqrtf(ss * (1.f / HID) + EPS);
    if (x)
        for (int e = 0; e < 4; e++) x[r * HID + t * 4 + e] = f2w(v[e] * rs * w1[t * 4 + e], H);
}

/* a linear-attention layer between its input projection and the delta
   rule, a block a (token, head): the convolution over the kernel's inputs
   (src [tokens][4]: 0..2 the shard's last three, 3 + i the row's token i),
   its activation, queries and keys over their lengths (X [shard, head][2 x
   tokens][128]: the keys' rows, then the queries', in half precision), beta
   and the decay. A prefill takes queries and keys as floats (qf, kf, no X),
   and its arrays hold NP tokens a head (the shard's, padded to whole
   chunks); a pass's hold its N.
   lin holds the input projection of every shard's rows (each) or, in layer
   0, where the rows are the embeddings whatever the shard, of the row once */
__global__ void conv_k(const bf16 *lin, int each, const bf16 *const *conv, int clen, const bf16 *w, const int *src, int N,
                       const float *negA, const float *dtb, __half *X, float *qf, float *kf, float *v, float *beta, float *g, int NP, bool H) {
    __shared__ float sh[4];
    size_t r = blockIdx.x / LH;
    int hd = blockIdx.x % LH, i = threadIdx.x;
    size_t b = r / N;
    int n = r % N;
    const bf16 *cs = conv[b];
    size_t lb = each ? b * N : 0;  // where the shard's rows of lin begin: every shard its own, or one for all
    float val[3];
    for (int part = 0; part < 3; part++) {
        int c = part * (LH * LD) + hd * LD + i;
        float acc = 0;
        for (int j = 0; j < KS; j++) {
            int s = src[n * KS + j];
            float in = s < KS - 1 ? bf2f(cs[(size_t)c * clen + clen - (KS - 1) + s]) : w2f(lin[(lb + s - (KS - 1)) * LIN + c], H);
            acc += in * bf2f(w[c * KS + j]);
        }
        float m = rbf(acc);
        val[part] = rbf(m * sigm(m));
    }
    float sq = bsum(val[0] * val[0], sh), sk = bsum(val[1] * val[1], sh);
    float kn = val[1] * rsqrtf(sk + EPS), qn = val[0] * rsqrtf(sq + EPS) * 0.08838834764831845f;  // 128 ** -0.5
    size_t at = ((b * LH + hd) * NP + n) * LD + i;
    if (X) {
        size_t bh2 = (b * LH + hd) * 2 * N;
        X[(bh2 + n) * LD + i] = __float2half(kn);
        X[(bh2 + N + n) * LD + i] = __float2half(qn);
    } else {
        qf[at] = qn;
        kf[at] = kn;
    }
    v[at] = val[2];
    if (i == 0) {
        size_t bh = (b * LH + hd) * NP + n;
        beta[bh] = rbf(sigm(w2f(lin[(lb + n) * LIN + LQKV + LH * LD + hd], H)));
        float a = w2f(lin[(lb + n) * LIN + LQKV + LH * LD + LH + hd], H) + dtb[hd];
        g[bh] = negA[hd] * (a > 20.f ? a : log1pf(expf(a)));
    }
}

/* The gated delta rule for the questions' tokens, each question starting
   from its shard's recurrent state. A token sees the opening all questions
   share and its own question up to itself (the row's tokens [0, same) and
   [start, itself]). The state is read, never written: a token's output is
   what the old state says to its query, decayed, plus what the tokens it
   sees have written since, and each token writes what the state and the
   tokens before it do not already say of its key.

   Its products are two batched cuBLAS calls over the (shard, head)s, on the
   tensor cores: the keys and queries with the state (R [2 x tokens][128]),
   and with the keys (G [2 x tokens][tokens]). The kernels around them: */

/* each token's decay summed over what it sees, a thread a (shard, head) */
__global__ void cum_k(const float *g, int N, int same, const int *start, float *cum, int BH) {
    size_t bh = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (bh >= (size_t)BH) return;
    const float *gg = g + bh * N;
    float *c = cum + bh * N;
    for (int t = 0; t < N; t++) c[t] = gg[t] + (t == 0 ? 0.f : t < same || t > start[t] ? c[t - 1] : same ? c[same - 1] : 0.f);
}

/* the shards' recurrent states (bf16, a pointer a shard) in half precision, one (shard, head) after another */
__global__ void state_k(const bf16 *const *rec, const int8_t *const *left, const int8_t *const *right, const uint8_t *const *rest,
                        const __half *const *scale, int rank, __half *S, size_t n) {
    size_t i = ((size_t)blockIdx.x * blockDim.x + threadIdx.x) * 4;
    if (i >= n) return;
    const size_t b = i / (LH * LD * LD), e = i % (LH * LD * LD);
    if (rec[b]) {
        const bf16 *p = rec[b] + e;
        for (int q = 0; q < 4; q++) S[i + q] = __float2half(bf2f(p[q]));
        return;
    }
    // a row's four entries from the low-rank product and the rest, rounded to bf16 as a kept matrix was;
    // they lie side by side in each of the right vectors, and are loaded together
    const int h = e / (LD * LD), r = e / LD % LD, j0 = e % LD;
    const int8_t *a = left[b] + ((size_t)h * LD + r) * rank, *c = right[b] + (size_t)h * rank * LD + j0;
    const float *fs = (const float *)(right[b] + (size_t)LH * rank * LD) + h * rank;  // each pair's scale, after the vectors
    const float sc = __half2float(scale[b][h * LD + r]);
    float x[4] = {0, 0, 0, 0};
    for (int k = 0; k < rank; k++) {
        const uint32_t v = *(const uint32_t *)(c + k * LD);
        const int ak = a[k];
        const float f = fs[k];
        for (int q = 0; q < 4; q++) x[q] += (float)(ak * (int8_t)(v >> (q * 8))) * f;
    }
    const int nibs = *(const uint16_t *)(rest[b] + ((size_t)h * LD + r) * (LD / 2) + (j0 >> 1));
    for (int q = 0; q < 4; q++) S[i + q] = __float2half(bf2f(f2bf(x[q] + (float)((nibs >> (q * 4) & 15) - 7) * sc)));
}

/* the two triangles the rule needs, made of G where it lies: a token's
   key's and its query's products with the key of a token it sees, each
   decayed from that token to this one, the key's times beta. A thread a
   (shard, head, token, token) */
__global__ void tri_k(float *G, const float *beta, const float *cum, int N, int same, const int *start, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t bh = i / ((size_t)N * N);
    int t = i / N % N, s = i % N;
    if (s > t || (s >= same && s < start[t])) return;
    float e = expf(cum[bh * N + t] - cum[bh * N + s]);
    G[(bh * 2 * N + t) * N + s] *= beta[bh * N + t] * e;
    G[(bh * 2 * N + N + t) * N + s] *= e;
}

/* a block a (shard, head) and a run of the row's tokens (from[run] up to
   to[run]: the opening all questions share, or one question's own tokens,
   which wait for nothing but the opening and so are solved side by side),
   a thread a column: the run's tokens in turn, each one's write (kept in R
   where what the state says to its key was) and its output */
__global__ void solve_k(const float *v, const float *beta, const float *cum, int N, int same, const int *start, const int *from,
                        const int *to, const float *G, float *R, float *out) {
    size_t bh = blockIdx.x, b = bh / LH;
    int hd = bh % LH, j = threadIdx.x;
    const float *Ab = G + bh * 2 * N * N, *Qb = Ab + (size_t)N * N;
    float *nb = R + bh * 2 * N * LD + j;
    const float *rq = nb + (size_t)N * LD;
    for (int t = from[blockIdx.y]; t < to[blockIdx.y]; t++) {
        float be = beta[bh * N + t], gr = expf(cum[bh * N + t]);
        float acc = (v[(bh * N + t) * LD + j] - nb[t * LD] * gr) * be, o = rq[t * LD] * gr;
        int e1 = t < same ? t : same;
        for (int s = 0; s < e1; s++) {
            float x = nb[s * LD];
            acc -= Ab[t * N + s] * x;
            o += Qb[t * N + s] * x;
        }
        if (t >= same)
            for (int s = start[t]; s < t; s++) {
                float x = nb[s * LD];
                acc -= Ab[t * N + s] * x;
                o += Qb[t * N + s] * x;
            }
        nb[t * LD] = acc;
        out[((b * N + t) * LH + hd) * LD + j] = o + Qb[t * N + t] * acc;
    }
}

/* the delta rule's output over its root mean square a head, times the
   norm's weight and the activation of z: what the output projection takes */
__global__ void gate_k(const float *out, const bf16 *lin, int each, int N, const float *w, bf16 *y, bool H) {
    __shared__ float sh[4];
    size_t r = blockIdx.x / LH;
    int hd = blockIdx.x % LH, j = threadIdx.x;
    float o = out[(r * LH + hd) * LD + j];
    float ss = bsum(o * o, sh);
    float hs = rbf(o * rsqrtf(ss * (1.f / LD) + EPS));
    float z = w2f(lin[(each ? r : r % N) * LIN + LQKV + hd * LD + j], H);
    y[r * (LH * LD) + hd * LD + j] = f2w(rbf(w[j] * hs) * (z * sigm(z)), H);
}

/* the MLP between its two products: act(gate) times up */
__global__ void swiglu_k(const bf16 *gu, bf16 *act, size_t n, bool H) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t r = i / MLP, c = i % MLP;
    float gt = w2f(gu[r * (2 * MLP) + c], H), up = w2f(gu[r * (2 * MLP) + MLP + c], H);
    act[i] = f2w(rbf(gt * sigm(gt)) * up, H);
}

/* an attention layer's queries and keys, a block a (token, head): each over
   its root mean square times 1 + w, its rotary channels turned to the
   token's position. Qp [rows][nq][256] the queries, Ko [rows][2][256] the
   keys; Qs, when given, the queries as the product with a shard's keys
   takes them, [shards][2][each x tokens][256]: times the scaling and, for
   int8 keys, the keys' scale a channel (bf16); for keys in half precision,
   halves */
__global__ void qk_k(const bf16 *lin, int LW, int N, int nq, int qstep, int kcol, const float *qn1, const float *kn1,
                     const float *cs, const float *sn, float scaling, bf16 *Qp, bf16 *Ko, bf16 *Qs, const float *const *kscale, bool H) {
    __shared__ float sh[8];
    __shared__ float nv[HD];
    size_t r = blockIdx.x / (nq + NG);
    int u = blockIdx.x % (nq + NG), c = threadIdx.x;
    size_t b = r / N;
    int n = r % N;
    bool isq = u < nq;
    int col = isq ? u * qstep : kcol + (u - nq) * HD;
    float raw = w2f(lin[r * LW + col + c], H);
    float ss = bsum(raw * raw, sh);
    float val = rbf(raw * rsqrtf(ss * (1.f / HD) + EPS) * (isq ? qn1[c] : kn1[c]));
    nv[c] = val;
    __syncthreads();
    if (c < 64) {
        float rot = c < 32 ? -nv[c + 32] : nv[c - 32];
        size_t f = r * 32 + (c & 31);
        val = rbf(rbf(val * cs[f]) + rbf(rot * sn[f]));
    }
    if (!isq) {
        Ko[(r * NG + (u - nq)) * HD + c] = f2bf(val);
        return;
    }
    Qp[(r * nq + u) * HD + c] = f2bf(val);
    if (Qs) {
        int each = nq / NG, gq = u / each, e = u % each;
        const float *ks = kscale[b * NG + gq];  // none: the shard's keys are halves, and so is what meets them
        Qs[(((b * NG + gq) * each + e) * N + n) * HD + c] = f2w(ks ? val * scaling * rbf(ks[c]) : val * scaling, !ks);
    }
}

/* the logits of a token's query over the tokens of the row it sees, into lg
   (a thread a token, by the place in what it sees), and how many they are */
static __device__ __forceinline__ int own_logits(const bf16 *qv, const bf16 *Ko, size_t b, int g, int n, int N, int same,
                                                 const int *start, float scaling, float *lg) {
    int e1 = n < same ? n + 1 : same, st = start[n];
    int L = e1 + (n >= same ? n - st + 1 : 0);
    for (int x = threadIdx.x; x < L; x += blockDim.x) {
        int s = x < e1 ? x : st + (x - e1);
        const bf16 *kv = Ko + ((b * N + s) * NG + g) * HD;
        float d = 0;
        for (int c = 0; c < HD; c++) d += bf2f(qv[c]) * scaling * bf2f(kv[c]);
        lg[x] = rbf(d);
    }
    __syncthreads();
    return L;
}

/* layer 3's attention, a block a (token, head): a token sees the row alone.
   The output goes through the gate, as the output projection takes it */
__global__ void alone_k(const bf16 *Qp, const bf16 *Ko, const bf16 *lin, int LW, int N, int same, const int *start,
                        float scaling, bf16 *y, bool H) {
    __shared__ float sh[8];
    __shared__ float lg[MAXN];
    size_t r = blockIdx.x / NQ;
    int hd = blockIdx.x % NQ, g = hd / (NQ / NG), c = threadIdx.x;
    size_t b = r / N;
    int n = r % N;
    int L = own_logits(Qp + (r * NQ + hd) * HD, Ko, b, g, n, N, same, start, scaling, lg);
    float m = -INFINITY;
    for (int x = c; x < L; x += HD) m = fmaxf(m, lg[x]);
    m = bmax(m, sh);
    float sum = 0;
    for (int x = c; x < L; x += HD) sum += expf(lg[x] - m);
    sum = bsum(sum, sh);
    int e1 = n < same ? n + 1 : same, st = start[n];
    float acc = 0;
    for (int x = 0; x < L; x++) {
        int s = x < e1 ? x : st + (x - e1);
        acc += rbf(expf(lg[x] - m) / sum) * w2f(lin[(b * N + s) * LW + NQ * 2 * HD + NG * HD + g * HD + c], H);
    }
    float gt = w2f(lin[r * LW + hd * 2 * HD + HD + c], H);
    y[r * (NQ * HD) + hd * HD + c] = f2w(rbf(acc) * rbf(sigm(gt)), H);
}

/* the int8 keys or values of every shard and head as bf16, the numbers as
   they are, laid one (shard, head) after another: a row of blocks a (shard,
   head), which says where its numbers lie (src, step), how many tokens it
   has (T) and where its rows go (off, in tokens). Four numbers are loaded
   and stored at once: the card's memory is what this waits for. A number of
   eight bits is exact in bf16, so its bits are the upper half of its
   float's */
static __device__ __forceinline__ uint32_t bf2of(uint32_t v) {  // the two lowest bytes of v, as two bf16
    return __float_as_uint((float)(int8_t)v) >> 16 | (__float_as_uint((float)(int8_t)(v >> 8)) & 0xffff0000u);
}
__global__ void cast_k(const int8_t *const *src, const long *step, const int *T, const int *off, bf16 *out) {
    int sg = blockIdx.y;
    size_t i = ((size_t)blockIdx.x * blockDim.x + threadIdx.x) * 4;
    if (i >= (size_t)T[sg] * HD) return;
    const uint32_t v = *(const uint32_t *)(src[sg] + (i / HD) * step[sg] + i % HD);
    *(uint2 *)(out + (size_t)off[sg] * HD + i) = make_uint2(bf2of(v), bf2of(v >> 16));
}

/* layer 7's softmax, a block a query row (a head of the group by a token)
   of a shard and group (a row of blocks each): over the shard's tokens
   (their logits in Lb, a (shard, group)'s [rows][T] after another) and the
   row's tokens it sees. The weights on the shard's tokens are written where
   the logits were, times the values' scale a token (so that the product
   with the int8 values is the product with the values; a shard whose
   values are halves has no scales, and its logits and weights are halves);
   those on the row's tokens go to wown [shard, group][rows][tokens] */
__global__ void soft_k(bf16 *Lb, const int *Ts, const int *off, const float *const *vscale, const bf16 *Qp, const bf16 *Ko, int N,
                       int same, const int *start, float scaling, float *wown) {
    __shared__ float sh[8];
    __shared__ float lg[MAXN];
    int sg = blockIdx.y, g = sg % NG, T = Ts[sg];
    size_t b = sg / NG;
    int row = blockIdx.x, each = NQ / NG, e = row / N, n = row % N, c = threadIdx.x;
    bf16 *lb = Lb + ((size_t)off[sg] * each * N + (size_t)row * T);
    const float *vs = vscale[sg];
    int L = own_logits(Qp + ((b * N + n) * NQ + g * each + e) * HD, Ko, b, g, n, N, same, start, scaling, lg);
    const bool half = !vs;
    float m = -INFINITY;
    for (int i = c; i < T; i += HD) m = fmaxf(m, w2f(lb[i], half));
    for (int x = c; x < L; x += HD) m = fmaxf(m, lg[x]);
    m = bmax(m, sh);
    float sum = 0;
    for (int i = c; i < T; i += HD) sum += expf(w2f(lb[i], half) - m);
    for (int x = c; x < L; x += HD) sum += expf(lg[x] - m);
    float inv = 1.f / bsum(sum, sh);
    for (int i = c; i < T; i += HD) {
        float p = rbf(expf(w2f(lb[i], half) - m) * inv);
        lb[i] = f2w(half ? p : p * rbf(vs[i]), half);
    }
    for (int x = c; x < L; x += HD) wown[((size_t)sg * each * N + row) * N + x] = rbf(expf(lg[x] - m) * inv);
}

/* layer 7's output, a block a (shard, group, query row): what the product
   with the shard's values gave (Ya) and the row's own tokens' values by
   their weights, through the gate */
__global__ void comb_k(const bf16 *Ya, const float *const *vscale, const float *wown, const bf16 *lin, int LW, int N, int same,
                       const int *start, bf16 *y, bool H) {
    int each = NQ / NG;
    size_t bg = blockIdx.x / (each * N), b = bg / NG;
    int row = blockIdx.x % (each * N), g = bg % NG, e = row / N, n = row % N, c = threadIdx.x, hd = g * each + e;
    size_t r = b * N + n;
    int e1 = n < same ? n + 1 : same, st = start[n];
    int L = e1 + (n >= same ? n - st + 1 : 0);
    const float *wo = wown + (bg * each * N + row) * N;
    float acc = w2f(Ya[(bg * each * N + row) * HD + c], !vscale[bg]);
    for (int x = 0; x < L; x++) {
        int s = x < e1 ? x : st + (x - e1);
        acc += wo[x] * w2f(lin[(b * N + s) * LW + NQ * 2 * HD + NG * HD + g * HD + c], H);
    }
    float gt = w2f(lin[r * LW + hd * 2 * HD + HD + c], H);
    y[r * (NQ * HD) + hd * HD + c] = f2w(rbf(acc) * rbf(sigm(gt)), H);
}

/* layer 11's softmax, a block a token of a shard and group (a row of
   blocks each): the largest logit and one over the sum, over the shard's
   tokens and the row's it sees, into stat [shard, group][tokens][2] */
__global__ void stat_k(const bf16 *Lb, const int *Ts, const int *off, const float *const *kscale, const bf16 *Qp, const bf16 *Ko, int N,
                       int same, const int *start, float scaling, float *stat) {
    __shared__ float sh[8];
    __shared__ float lg[MAXN];
    int sg = blockIdx.y, g = sg % NG, T = Ts[sg], n = blockIdx.x, c = threadIdx.x;
    size_t b = sg / NG;
    const bf16 *lb = Lb + ((size_t)off[sg] * N + (size_t)n * T);
    const bool half = !kscale[sg];
    int L = own_logits(Qp + ((b * N + n) * NG + g) * HD, Ko, b, g, n, N, same, start, scaling, lg);
    float m = -INFINITY;
    for (int i = c; i < T; i += HD) m = fmaxf(m, w2f(lb[i], half));
    for (int x = c; x < L; x += HD) m = fmaxf(m, lg[x]);
    m = bmax(m, sh);
    float sum = 0;
    for (int i = c; i < T; i += HD) sum += expf(w2f(lb[i], half) - m);
    for (int x = c; x < L; x += HD) sum += expf(lg[x] - m);
    sum = bsum(sum, sh);
    if (c == 0) {
        stat[((size_t)sg * N + n) * 2] = m;
        stat[((size_t)sg * N + n) * 2 + 1] = 1.f / sum;
    }
}

/* what a question's tokens pay to each of a shard's tokens, the two heads
   summed, into mass [shard][questions][TM]: a thread a (question, token of
   the shard), a row of blocks a shard, over the rows of the question that
   are read (rows [first, first + count)) */
__global__ void mass_k(const bf16 *Lb, const int *Ts, const int *off, const float *const *kscale, const float *stat, const int *rows,
                       const int *first, const int *count, const float *share, int K, int N, float *mass, int TM) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x, b = blockIdx.y;
    int k = i / TM, t = i % TM, T = Ts[b * NG];
    if (k >= K || t >= T) return;
    float acc = 0;
    for (int g = 0; g < NG; g++) {
        size_t sg = b * NG + g;
        const bf16 *lb = Lb + (size_t)off[sg] * N + t;
        const float *st = stat + sg * N * 2;
        const bool half = !kscale[sg];
        for (int x = first[k]; x < first[k] + count[k]; x++) {
            int n = rows[x];
            acc += expf(w2f(lb[(size_t)n * T], half) - st[n * 2]) * st[n * 2 + 1];
        }
    }
    mass[(b * K + k) * TM + t] = share[k] * acc;
}

/* a paragraph's score: the mass over its tokens, a thread a (shard, question, paragraph) */
__global__ void span_k(const float *mass, int TM, const int *span, const int *lens, int B, int K, int P, float *out) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= (size_t)B * K * P) return;
    int p = i % P, k = (i / P) % K, b = i / P / K;
    int a = span[((size_t)b * P + p) * 2], e = span[((size_t)b * P + p) * 2 + 1];
    if (e > lens[b]) e = lens[b];
    const float *m = mass + ((size_t)b * K + k) * TM;
    float acc = 0;
    for (int t = a; t < e; t++) acc += m[t];
    out[i] = acc;
}

// ---------------------------------------------------------------- reading a shard for the first time

#define CH 64  // the delta rule's chunk when a shard is read: as the model's own forward takes it

/* each token's decay summed from its chunk's first token on, a thread a (head, chunk) */
__global__ void pcum_k(const float *g, float *cum, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    float acc = 0;
    for (int t = 0; t < CH; t++) cum[i * CH + t] = acc += g[i * CH + t];
}

/* the two triangles of every chunk, made of the products where they lie:
   U [t][s] a token's key (times beta) with an earlier token's key, I [t][s]
   its query with a key up to its own, each decayed from that token to this
   one. A thread a (head, chunk, token, token) */
__global__ void ptri_k(float *U, float *I, const float *beta, const float *cum, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t hc = i / (CH * CH);
    int t = i / CH % CH, s = i % CH;
    if (s > t) {  // a later token: none of it (I is multiplied whole)
        I[i] = 0;
        return;
    }
    float e = expf(cum[hc * CH + t] - cum[hc * CH + s]);
    U[i] *= beta[hc * CH + t] * e;
    I[i] *= e;
}

/* a chunk's unit triangular system solved for its two right sides, a block
   a (head, chunk), a thread a column: what each token would write were the
   state empty (from its value times beta, written where the value was), and
   its key as the state at the chunk's start is read by it (kq's first half
   for the chunk, from its key times beta, decayed from the chunk's start).
   Every step is written out, so that a column's numbers stay in registers:
   in arrays, which lie in memory, the solve took eleven times as long. The
   products are fused by name: left to the compiler, which of the first two
   it fuses is its choice, and the last bits of a state with it */
__global__ void psolve_k(const float *U, const float *k, float *v, const float *beta, const float *cum, float *kq) {
    size_t hc = blockIdx.x;
    int j = threadIdx.x;
    const float *u = U + hc * CH * CH;
    float a[CH], b[CH];
#pragma unroll
    for (int t = 0; t < CH; t++) {
        size_t at = (hc * CH + t) * LD + j;
        float be = beta[hc * CH + t], x = v[at] * be, y = k[at] * be * expf(cum[hc * CH + t]);
#pragma unroll
        for (int s = 0; s < t; s++) {
            const float w = u[t * CH + s];
            x = fmaf(-w, a[s], x);
            y = fmaf(-w, b[s], y);
        }
        v[at] = a[t] = x;
        kq[at + hc * CH * LD] = b[t] = y;
    }
}

/* queries decayed from their chunk's start (kq's second half for each
   chunk) and keys decayed to its end, where they lie: a thread a (head,
   token, channel) */
__global__ void pdecay_k(const float *q, float *k, const float *cum, float *kq, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t ht = i / LD, hc = ht / CH;
    kq[i + (hc + 1) * CH * LD] = q[i] * expf(cum[ht]);
    k[i] *= expf(cum[hc * CH + CH - 1] - cum[ht]);
}

/* a chunk's step between its products: what its tokens write (v, where it
   lies), less what the state at the chunk's start already says of their keys
   (say's first half), and the state decayed over the chunk. A thread an
   entry of either */
__global__ void pstep_k(float *v, const float *say, float *S, const float *cum, int chunk, int TP) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const size_t a = (size_t)LH * CH * LD, b = (size_t)LH * LD * LD;
    if (i < a) {
        size_t h = i / (CH * LD), e = i % (CH * LD);
        v[(h * TP + (size_t)chunk * CH) * LD + e] -= say[(h * TP + (size_t)chunk * CH) * 2 * LD + e];
    } else if (i < a + b) {
        i -= a;
        S[i] *= expf(cum[(i / (LD * LD)) * TP + (size_t)chunk * CH + CH - 1]);
    }
}

/* gate_k for a shard's own tokens: the delta rule's output lies a head after another, in say's second half for each chunk */
__global__ void pgate_k(const float *say, int TP, const bf16 *lin, const float *w, bf16 *y) {
    __shared__ float sh[4];
    size_t r = blockIdx.x / LH;
    int hd = blockIdx.x % LH, j = threadIdx.x;
    float o = say[(((size_t)hd * TP + r) + (r / CH + (size_t)hd * TP / CH + 1) * CH) * LD + j];
    float ss = bsum(o * o, sh);
    float hs = rbf(o * rsqrtf(ss * (1.f / LD) + EPS));
    float z = bf2f(lin[r * LIN + LQKV + hd * LD + j]);
    y[r * (LH * LD) + hd * LD + j] = f2bf(rbf(w[j] * hs) * (z * sigm(z)));
}

/* a linear-attention layer's last CW inputs of its convolution, [6144][CW]:
   what the tokens after these n read. With fewer tokens than that the
   earliest are the last of before's */
__global__ void ptaps_k(const bf16 *lin, int n, const bf16 *before, bf16 *conv) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= LQKV * CW) return;
    int c = i / CW, t = n - CW + i % CW;
    conv[i] = t < 0 ? before[c * CW + CW + t] : lin[(size_t)t * LIN + c];
}

/* the queries of a run of tokens as the product with the keys takes them: a
   head of the group after another, times the scaling. A thread a number */
__global__ void prows_k(const bf16 *Qp, int g, int r0, int rows, float scaling, bf16 *Qr) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const int each = NQ / NG;
    if (i >= (size_t)each * rows * HD) return;
    int e = i / ((size_t)rows * HD), n = i / HD % rows, c = i % HD;
    Qr[i] = f2bf(bf2f(Qp[(((size_t)r0 + n) * NQ + g * each + e) * HD + c]) * scaling);
}

/* the softmax of a token over the tokens up to itself, a block a query row:
   the weights written where the logits were (Lb [rows][keys]), none on a
   later token */
__global__ void causal_k(bf16 *Lb, int keys, int r0, int rows) {
    __shared__ float sh[8];
    bf16 *lb = Lb + (size_t)blockIdx.x * keys;
    int c = threadIdx.x, own = r0 + blockIdx.x % rows + 1;  // the tokens it sees
    float m = -INFINITY;
    for (int i = c; i < own; i += HD) m = fmaxf(m, bf2f(lb[i]));
    m = bmax(m, sh);
    float sum = 0;
    for (int i = c; i < own; i += HD) sum += expf(bf2f(lb[i]) - m);
    float inv = 1.f / bsum(sum, sh);
    for (int i = c; i < keys; i += HD) lb[i] = i < own ? f2bf(expf(bf2f(lb[i]) - m) * inv) : 0;
}

/* an attention layer's output for a run of tokens through the gate, a thread a number */
__global__ void pcomb_k(const bf16 *Ya, const bf16 *lin, int LW, int g, int r0, int rows, bf16 *y) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const int each = NQ / NG;
    if (i >= (size_t)each * rows * HD) return;
    int e = i / ((size_t)rows * HD), n = i / HD % rows, c = i % HD, hd = g * each + e;
    size_t r = (size_t)r0 + n;
    y[r * (NQ * HD) + hd * HD + c] = f2bf(bf2f(Ya[i]) * rbf(sigm(bf2f(lin[r * LW + hd * 2 * HD + HD + c]))));
}

/* columns of every row copied out a token after another: wide numbers from column col of lin's rows */
__global__ void pcols_k(const bf16 *lin, int LW, int col, int wide, bf16 *out, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    out[i] = lin[(i / wide) * LW + col + i % wide];
}

// ---------------------------------------------------------------- unpacking a coded state

struct Bin {  // where a coefficient's bin lies in a token's bytes, and half its step
    int lo;
    short shift, mask2, odd;
    __half halfstep;
};

// halves as PyTorch's half-precision arithmetic leaves them: every product and every sum rounded to a half
static __device__ __forceinline__ float h2f(__half a) { return __half2float(a); }
static __device__ __forceinline__ float rh(float x) { return __half2float(__float2half(x)); }

/* a token's coefficients from its bytes, a block a token (its bytes read
   once into shared memory), a thread a coefficient in turn: a bin is at
   most eight bits, so it is in the two bytes from its first bit's on; its
   middle is (twice its number less odd) half steps */
__global__ void coef_k(const uint8_t *joint, int bytes, const Bin *bin, int K, __half *C) {
    extern __shared__ uint8_t tb[];
    const size_t t = blockIdx.x;
    for (int i = threadIdx.x; i < bytes; i += blockDim.x) tb[i] = joint[t * bytes + i];
    __syncthreads();
    __half *out = C + t * K;
    for (int j = threadIdx.x; j < K; j += blockDim.x) {
        const Bin b = bin[j];
        unsigned two = ((unsigned)tb[b.lo] | (b.lo + 1 < bytes ? (unsigned)tb[b.lo + 1] << 8 : 0u)) << 1;
        int m = (int)((two >> b.shift) & (unsigned)b.mask2) - b.odd;
        out[j] = __float2half((float)m * __half2float(b.halfstep));
    }
}

/* a row as the model holds it, from the row the book gives: the keys'
   rotary channels turned forward to the token's position (a pair of
   channels a thread) and the values put back over their root mean squares.
   col is a place in the row; the pair's other channel is 32 on */
static __device__ __forceinline__ void finish(__half *row, int col, const __half *in, const __half *mean, const float *cs, const float *sn,
                                              float rms0, float rms1) {
    int blk = col >> 8, c = col & 255;
    bool key = blk != 2 && blk != 3;
    if (key && c < 64) {
        if (c >= 32) return;  // written with its pair
        float a = h2f(in[col]), b = h2f(in[col + 32]);
        if (mean) a = rh(a + h2f(mean[col])), b = rh(b + h2f(mean[col + 32]));
        row[col] = __float2half(rh(a * rh(cs[c])) + rh(-b * rh(sn[c])));
        row[col + 32] = __float2half(rh(b * rh(cs[c + 32])) + rh(a * rh(sn[c + 32])));
        return;
    }
    float a = h2f(in[col]);
    if (mean) a = rh(a + h2f(mean[col]));
    row[col] = __float2half(key ? a : a * (blk == 2 ? rms0 : rms1));
}

/* every row finished where the product left it, a block a token, a thread
   a place in each of its six heads of 256 in turn (so that a warp is all
   keys or all values) */
__global__ void rows_k(__half *y, const __half *mean, const __half *rms, const float *cos, const float *sin, int T) {
    const size_t t = blockIdx.x;
    __half *row = y + t * 1536;
    const float r0 = __half2float(rms[t]), r1 = __half2float(rms[T + t]);
    for (int col = threadIdx.x; col < 1536; col += 256) finish(row, col, row, mean, cos + t * 64, sin + t * 64, r0, r1);
}

/* the tokens kept exact: their rows as they were kept, finished the same way, over what the book gave */
__global__ void exact_k(__half *y, const int *at, const __half *rows, const __half *rms, const float *cos, const float *sin, int T, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t t = at[i / 1536];
    finish(y + t * 1536, i % 1536, rows + (i / 1536) * 1536, nullptr, cos + t * 64, sin + t * 64, __half2float(rms[t]), __half2float(rms[T + t]));
}

/* a scale as model.int8 makes it: the largest magnitude, floored, over 127, in half precision */
static __device__ __forceinline__ float scale_of(float most) {
    return __half2float(__float2half(__half2float(__float2half(fmaxf(most, 6.103515625e-05f))) / 127.f));
}

/* the keys' scales, one a channel over the tokens: a block a (keys head of
   the four, channel); scales [4][256]: layer 7's two heads, then layer 11's */
__global__ void kscale_k(const __half *y, int T, float *scales) {
    __shared__ float sh[8];
    int blk = blockIdx.x >> 8, c = blockIdx.x & 255, col = (blk < 2 ? blk : blk + 2) * 256 + c;
    float m = 0;
    for (int t = threadIdx.x; t < T; t += blockDim.x) m = fmaxf(m, fabsf(__half2float(y[(size_t)t * 1536 + col])));
    m = bmax(m, sh);
    if (threadIdx.x == 0) scales[blockIdx.x] = scale_of(m);
}

/* the values' scales, one a token over the channels: a block a (token, head); scales [2][T] */
__global__ void vscale_k(const __half *y, int T, float *scales) {
    __shared__ float sh[8];
    size_t t = blockIdx.x >> 1;
    int g = blockIdx.x & 1;
    float m = bmax(fabsf(__half2float(y[t * 1536 + 512 + g * 256 + threadIdx.x])), sh);
    if (threadIdx.x == 0) scales[(size_t)g * T + t] = scale_of(m);
}

/* the rows as int8 over their scales, a thread a (token, place): k7, v7, k11 [T][2][256] */
__global__ void int8_k(const __half *y, int T, const float *ks, const float *vs, int8_t *k7, int8_t *v7, int8_t *k11, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t t = i / 1536;
    int col = i % 1536, blk = col >> 8, c = col & 255;
    float sc = blk < 2 ? ks[blk * 256 + c] : blk < 4 ? vs[(size_t)(blk - 2) * T + t] : ks[(blk - 2) * 256 + c];
    int8_t q = (int8_t)rintf(__half2float(__float2half(__half2float(y[i]) / sc)));
    (blk < 2 ? k7 : blk < 4 ? v7 : k11)[t * 512 + (col & 511)] = q;
}

// ---------------------------------------------------------------- the weights

struct Tensor {
    const uint8_t *data = nullptr;
    std::string dtype;
    std::vector<long> shape;
    size_t count() const {
        size_t n = 1;
        for (long s : shape) n *= s;
        return n;
    }
};

struct File {
    const uint8_t *map = nullptr;
    size_t size = 0, base = 0;
    std::string head;
    bool open(const char *path) {
        int fd = ::open(path, O_RDONLY);
        if (fd < 0) return false;
        struct stat st;
        fstat(fd, &st);
        size = st.st_size;
        map = (const uint8_t *)mmap(nullptr, size, PROT_READ, MAP_PRIVATE, fd, 0);
        ::close(fd);
        if (map == MAP_FAILED) return false;
        uint64_t n;
        memcpy(&n, map, 8);
        head.assign((const char *)map + 8, n);
        base = 8 + n;
        return true;
    }
    /* the entry of a tensor in the header: "name":{"dtype":"..","shape":[..],"data_offsets":[a,b]} */
    bool find(const std::string &name, Tensor &t) const {
        size_t at = head.find("\"" + name + "\":{");
        if (at == std::string::npos) return false;
        size_t end = head.find('}', at);
        std::string e = head.substr(at, end - at);
        size_t d = e.find("\"dtype\":\"");
        t.dtype = e.substr(d + 9, e.find('"', d + 9) - d - 9);
        auto list = [&](const char *key) {
            std::vector<long> out;
            size_t a = e.find(key);
            a = e.find('[', a) + 1;
            size_t z = e.find(']', a);
            const char *p = e.c_str() + a, *stop = e.c_str() + z;
            while (p < stop) {
                char *nx;
                long v = strtol(p, &nx, 10);
                if (nx == p) break;
                out.push_back(v);
                p = nx;
                while (p < stop && (*p == ',' || *p == ' ')) p++;
            }
            return out;
        };
        t.shape = list("\"shape\"");
        std::vector<long> off = list("\"data_offsets\"");
        if (off.size() != 2) return false;
        t.data = map + base + off[0];
        return true;
    }
};

/* a projection's weights, as cuBLAS reads them: in half precision, for the
   passes' products that sum in halves; and the few bf16 numbers of the file
   the halves do not hold exactly (beyond their range, or too fine below
   it), by place, so that a prefill multiplies by the file's numbers */
struct Mat {
    __half *w = nullptr;
    size_t n = 0;
    unsigned *at = nullptr;  // [fixes]
    bf16 *was = nullptr;     // [fixes]
    int fixes = 0;
};

struct Layer {
    bool linear = false;
    Mat Win, Wout, Wgu, Wd;  // the stacked projections
    float *n1 = nullptr, *n2 = nullptr;                                    // 1 + w of the two norms
    bf16 *convw = nullptr;
    float *negA = nullptr, *dtb = nullptr, *gw = nullptr;
    float *qn = nullptr, *kn = nullptr;
};

struct Buf {
    void *p = nullptr;
    size_t cap = 0;
};

enum { P_SETUP, P_NORM, P_GEMM, P_CONV, P_CUM, P_READS, P_DELTA, P_GATE, P_MLP, P_QK, P_ALONE, P_CAST, P_AGEMM, P_SOFT, P_COMB, P_READ, P_OUT, P_UCOEF, P_UGEMM, P_UROWS, P_UINT8, P_FDENSE, P_FDELTA, P_FATT, P_FREST, P_FPACK, P_TWAIT, P_TROOM, P_COUNT };
static const char *PNAMES[P_COUNT] = {"setup", "norm", "dense", "conv", "delta: decay, state", "delta: products", "delta: solve", "gate", "swiglu", "qk", "alone", "cast",
                                      "attention products", "softmax", "combine", "readout", "out", "unpack: coefficients",
                                      "unpack: product", "unpack: rows", "unpack: int8", "prefill: dense",
                                      "prefill: delta rule", "prefill: attention", "prefill: the rest", "prefill: packing", "take: its transfer's end",
                                      "take: room on the device"};

struct F2 {
    File file;
    std::unique_ptr<bf16[]> embed;  // [words][1024]
    Layer layer[LAYERS];
    // a tail pass's own weights, when a file of them was given (f2_tail_weights): each layer as the model's, but for
    // the projections that file holds. A shard is read (prefill) with the model's own, so a kept state is the same
    File tfile;
    Layer tlayer[LAYERS];
    bool tailed = false;
    cublasHandle_t cb = nullptr;
    float invf[32];
    int stop = -1;
    long hidden = 0;
    size_t rows = 0;  // the last pass's shards by tokens: its queries are in Qp and Q11
    bool prof = false;
    double secs[P_COUNT] = {0};
    double mark = 0;
    std::mutex one;  // a pass at a time: the buffers are the handle's
    // the book: coefficients, bytes a token, the recurrent states' rank, the error over the median's that keeps a token exact
    int K = 0, bytes = 0, rank = 0;
    float exact = 0;
    Bin *bin = nullptr;                                           // each coefficient's place in a token's bytes
    __half *back = nullptr, *mean = nullptr;                      // to decode: [K][1536], [1536]
    float *fwd = nullptr, *mean32 = nullptr, *step = nullptr, *halfw = nullptr;  // to code: [K][1536], [1536], [K], [K]
    int *firstbit = nullptr, *bytefirst = nullptr;               // each coefficient's first bit; each byte's first coefficient
    float *probe = nullptr;                                       // the recurrent states' subspaces are found from it: [128][rank + 8]
    Buf cosb, sinb;                                               // the rotary angles' cosines and sines, [angles][64]
    int angles = 0;
    std::vector<struct Dev *> devs;                               // the unpacked states, by handle - 1
    std::vector<struct Ticket *> tickets;                         // the staged ones, by ticket - 1
    std::mutex staging;
    cudaStream_t sent = nullptr;                                  // the stream packed states are sent on
    struct Slab *slabs = nullptr;
    int nslabs = 0, slab = 0;
    size_t slab_bytes = 0;
    Buf Wb;  // a projection's weights as bf16, for a prefill's product
    Buf h, x, o, lin, y, act, X, S, Rd, G, v, beta, g, out, Qp, Ko, Qs, Kb, Lb, Ya, wown, mass, stat, emb, tab, ptr, sc, res, cum, C, Y, us, Q11;
};

static std::atomic<long> HELD{0};  // the device bytes held through the two calls below

static cudaError_t dalloc(void **p, size_t bytes) {
    cudaError_t e = cudaMalloc(p, bytes ? bytes : 8);
    if (e == cudaSuccess) HELD += (long)bytes;
    return e;
}

static void dfree(void *p, size_t bytes) {
    if (!p) return;
    cudaFree(p);
    HELD -= (long)bytes;
}

/* Blocks that live for a pass or two (a packed state on its way, a state
   scored in passing) come from a pool: the device's own allocator takes
   most of a millisecond to give and to take back a block, more than half of
   what unpacking a state costs. A block's size is rounded up to one of a few
   (its top four bits), a freed block is kept for the next of its size while
   the pool is under its cap, and the whole pool is given back when the
   device has no room for something else */
#include <map>
static std::mutex POOL_LOCK;
static std::multimap<size_t, void *> POOL;
static size_t POOLED = 0;
static const size_t POOL_CAP = (size_t)768 << 20;

static size_t rounded(size_t bytes) {
    size_t step = 1 << 16;
    while (step * 16 < bytes) step <<= 1;
    return (bytes + step - 1) / step * step;
}

static void drain() {
    std::lock_guard<std::mutex> lock(POOL_LOCK);
    for (auto &b : POOL) dfree(b.second, b.first);
    POOL.clear();
    POOLED = 0;
}

static std::atomic<bool> STARVED{false};  // an allocation found no room on the device, the pool given back: what again() asks

/* device memory, the pool given back first when there is none */
static cudaError_t dalloc_hard(void **p, size_t bytes) {
    cudaError_t e = dalloc(p, bytes);
    if (e == cudaSuccess) return e;
    cudaGetLastError();
    drain();
    e = dalloc(p, bytes);
    if (e != cudaSuccess) {
        *p = nullptr;
        cudaGetLastError();
        STARVED = true;
    }
    return e;
}

static void *palloc(size_t bytes) {
    const size_t n = rounded(bytes);
    {
        std::lock_guard<std::mutex> lock(POOL_LOCK);
        auto it = POOL.find(n);
        if (it != POOL.end()) {
            void *p = it->second;
            POOL.erase(it);
            POOLED -= n;
            return p;
        }
    }
    void *p = nullptr;
    return dalloc_hard(&p, n) == cudaSuccess ? p : nullptr;
}

static void pfree(void *p, size_t bytes) {
    if (!p) return;
    const size_t n = rounded(bytes);
    std::lock_guard<std::mutex> lock(POOL_LOCK);
    if (POOLED + n > POOL_CAP) return dfree(p, n);
    POOL.insert({n, p});
    POOLED += n;
}

static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

static bool fail(const char *what, int code) {
    fprintf(stderr, "f2pass: %s (%d)\n", what, code);
    return false;
}
#define CU(call)                                                         \
    do {                                                                 \
        cudaError_t e_ = (call);                                         \
        if (e_ != cudaSuccess) return fail(cudaGetErrorString(e_), __LINE__); \
    } while (0)
#define BL(call)                                               \
    do {                                                       \
        cublasStatus_t s_ = (call);                            \
        if (s_ == CUBLAS_STATUS_ALLOC_FAILED) STARVED = true;  \
        if (s_ != CUBLAS_STATUS_SUCCESS) return fail("cublas", (int)s_ * 100000 + __LINE__); \
    } while (0)

static bool room(Buf &b, size_t bytes) {
    if (b.cap >= bytes) return true;
    dfree(b.p, b.cap);
    b.p = nullptr, b.cap = 0;
    CU(dalloc_hard(&b.p, bytes + bytes / 4));
    b.cap = bytes + bytes / 4;
    return true;
}

/* What the handle holds on the device that no call has in hand is given
   back: the pool's blocks, and the buffers of the passes and of the unpack,
   which only grow and which the next call takes again as it needs them. For
   when the device has no room for the call in hand: a pass over long shards
   leaves buffers of a gigabyte and more, and the first reading of a long
   shard needs two of its own. The weights, the book, the states and what
   is on its way to the device stay. The caller holds c->one */
static void shed(F2 *c) {
    cudaDeviceSynchronize();  // nothing queued still writes into them
    cudaGetLastError();
    drain();
    for (Buf *b : {&c->h, &c->x, &c->o, &c->lin, &c->y, &c->act, &c->X, &c->S, &c->Rd, &c->G, &c->v, &c->beta, &c->g, &c->out, &c->Qp, &c->Ko,
                   &c->Qs, &c->Kb, &c->Lb, &c->Ya, &c->wown, &c->mass, &c->stat, &c->emb, &c->tab, &c->ptr, &c->sc, &c->res, &c->cum, &c->C,
                   &c->Y, &c->us, &c->Q11, &c->cosb, &c->sinb, &c->Wb}) {
        dfree(b->p, b->cap);
        b->p = nullptr, b->cap = 0;
    }
    c->angles = 0, c->rows = 0, c->hidden = 0;  // the tables of angles are made again, and the last pass's queries and hidden states are gone
    fprintf(stderr, "f2pass: the device was full: the pool and the passes' buffers were given back\n");
}

/* a call made, and made once more after shed when it failed because the
   device had no room: what stands beside the states is then the call's own
   and nothing left by the calls before it. 0; or -1 when the call failed;
   or -2 when it failed the second time too for want of room (the caller of
   the library may then give up states and call again). The caller holds
   c->one */
template <class F> static int again(F2 *c, F call) {
    STARVED = false;
    if (call()) return 0;
    if (!STARVED.exchange(false)) return -1;
    shed(c);
    if (call()) return 0;
    return STARVED.exchange(false) ? -2 : -1;
}

/* a tensor by its name: first's when first is given and holds it, else f's */
static bool found(const File &f, const File *first, const std::string &name, Tensor &t) {
    return (first && first->find(name, t)) || f.find(name, t);
}

/* tensors of the file as bf16 on the device, one after another (stacked rows) */
static bool stack(const File &f, const std::vector<std::pair<std::string, std::pair<long, long>>> &parts, bf16 **out, const File *first = nullptr) {
    size_t total = 0;
    std::vector<Tensor> ts;
    for (auto &p : parts) {
        Tensor t;
        if (!found(f, first, p.first, t)) return fail(p.first.c_str(), 404);
        if (t.dtype != "BF16") return fail("a projection that is not bf16", 0);
        ts.push_back(t);
        long rows = p.second.second < 0 ? t.shape[0] : p.second.second;
        total += rows * (t.count() / t.shape[0]);
    }
    CU(dalloc((void **)out, total * 2));
    size_t at = 0;
    for (size_t i = 0; i < parts.size(); i++) {
        size_t wide = ts[i].count() / ts[i].shape[0];
        long first = parts[i].second.first, rows = parts[i].second.second < 0 ? ts[i].shape[0] : parts[i].second.second;
        CU(cudaMemcpy(*out + at, ts[i].data + first * wide * 2, rows * wide * 2, cudaMemcpyHostToDevice));
        at += rows * wide;
    }
    return true;
}

/* a bf16 number as a half, and the places of those the half does not hold
   exactly, counted (at null) or written with their numbers */
__global__ void tohalf_k(const bf16 *a, __half *h, size_t n, int *count, unsigned *at, bf16 *was) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    __half v = __float2half(bf2f(a[i]));
    h[i] = v;
    if (f2bf(__half2float(v)) != a[i]) {
        int k = atomicAdd(count, 1);
        if (at) at[k] = (unsigned)i, was[k] = a[i];
    }
}

/* the halves back as bf16, the file's numbers where they differ */
__global__ void tobf_k(const __half *h, bf16 *a, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) a[i] = f2bf(__half2float(h[i]));
}

__global__ void fix_k(const unsigned *at, const bf16 *was, int fixes, bf16 *a) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < fixes) a[at[i]] = was[i];
}

static bool stack(const File &f, const std::vector<std::pair<std::string, std::pair<long, long>>> &parts, Mat *m, const File *first = nullptr) {
    bf16 *b = nullptr;
    if (!stack(f, parts, &b, first)) return false;
    size_t n = 0;
    for (auto &p : parts) {
        Tensor t;
        found(f, first, p.first, t);
        n += (p.second.second < 0 ? t.shape[0] : p.second.second) * (t.count() / t.shape[0]);
    }
    int *count;
    CU(cudaMalloc((void **)&count, 4));
    CU(cudaMemset(count, 0, 4));
    m->n = n;
    CU(dalloc((void **)&m->w, n * 2));
    const unsigned blocks = (unsigned)((n + 255) / 256);
    tohalf_k<<<blocks, 256>>>(b, m->w, n, count, nullptr, nullptr);
    CU(cudaMemcpy(&m->fixes, count, 4, cudaMemcpyDeviceToHost));
    CU(dalloc((void **)&m->at, (size_t)m->fixes * 4));
    CU(dalloc((void **)&m->was, (size_t)m->fixes * 2));
    CU(cudaMemset(count, 0, 4));
    tohalf_k<<<blocks, 256>>>(b, m->w, n, count, m->at, m->was);
    CU(cudaDeviceSynchronize());
    cudaFree(count);
    dfree(b, n * 2);
    return true;
}

/* a small tensor of the file as the model holds it (bf16) widened to floats, f applied, on the device */
template <class F> static bool vec(const File &f, const std::string &name, float **out, F fn) {
    Tensor t;
    if (!f.find(name, t)) return fail(name.c_str(), 404);
    std::vector<float> v(t.count());
    for (size_t i = 0; i < v.size(); i++) {
        float x;
        if (t.dtype == "BF16") {
            bf16 h;
            memcpy(&h, t.data + i * 2, 2);
            x = bf2f(h);
        } else if (t.dtype == "F32") {
            memcpy(&x, t.data + i * 4, 4);
            x = rbf(x);
        } else
            return fail("a vector of an unknown type", 0);
        v[i] = fn(x);
    }
    CU(dalloc((void **)out, v.size() * 4));
    CU(cudaMemcpy(*out, v.data(), v.size() * 4, cudaMemcpyHostToDevice));
    return true;
}

/* a layer's stacked attention projections, each tensor first's when first holds it. A full-attention layer's are
   its query, key and value projections and its output's; the top layer's only the queries of the two heads that are
   read (3 and 4) and the keys; a linear layer's its four input projections and its output's */
static bool projections(const File &f, const File *first, int li, Layer &L) {
    auto all = [](const std::string &n) { return std::make_pair(n, std::make_pair(0L, -1L)); };
    std::string p = "model.language_model.layers." + std::to_string(li) + ".";
    if (L.linear) {
        std::string a = p + "linear_attn.";
        return stack(f, {all(a + "in_proj_qkv.weight"), all(a + "in_proj_z.weight"), all(a + "in_proj_b.weight"), all(a + "in_proj_a.weight")}, &L.Win, first) &&
               stack(f, {all(a + "out_proj.weight")}, &L.Wout, first);
    }
    std::string a = p + "self_attn.";
    if (li == TOP)
        return stack(f, {{a + "q_proj.weight", {3 * 2 * HD, HD}}, {a + "q_proj.weight", {4 * 2 * HD, HD}}, all(a + "k_proj.weight")}, &L.Win, first);
    return stack(f, {all(a + "q_proj.weight"), all(a + "k_proj.weight"), all(a + "v_proj.weight")}, &L.Win, first) &&
           stack(f, {all(a + "o_proj.weight")}, &L.Wout, first);
}

static bool load(F2 *c, const char *path) {
    if (!c->file.open(path)) return fail("cannot read the weights", 0);
    const File &f = c->file;
    Tensor e;
    if (!f.find("model.language_model.embed_tokens.weight", e) || e.dtype != "BF16") return fail("no embeddings", 0);
    // the embeddings in memory of their own, read in one go: from the file's mapping a shard's rows came a page and a
    // seek at a time whenever the system had dropped them, one to seven seconds a shard on a hard disk
    const size_t bytes = e.count() * 2, lead = (uintptr_t)e.data % 4096;
    c->embed.reset(new bf16[e.count()]);
    madvise((void *)(e.data - lead), bytes + lead, MADV_WILLNEED);
    memcpy(c->embed.get(), e.data, bytes);
    madvise((void *)(e.data - lead), bytes + lead, MADV_DONTNEED);
    auto all = [](const std::string &n) { return std::make_pair(n, std::make_pair(0L, -1L)); };
    auto plus1 = [](float w) { return 1.f + w; };
    auto same = [](float w) { return w; };
    for (int li = 0; li < LAYERS; li++) {
        Layer &L = c->layer[li];
        std::string p = "model.language_model.layers." + std::to_string(li) + ".";
        L.linear = li % 4 != 3;
        if (!vec(f, p + "input_layernorm.weight", &L.n1, plus1)) return false;
        if (!projections(f, nullptr, li, L)) return false;
        if (L.linear) {
            std::string a = p + "linear_attn.";
            if (!stack(f, {all(a + "conv1d.weight")}, &L.convw)) return false;
            if (!vec(f, a + "A_log", &L.negA, [](float w) { return -expf(w); })) return false;
            if (!vec(f, a + "dt_bias", &L.dtb, same)) return false;
            if (!vec(f, a + "norm.weight", &L.gw, same)) return false;
        } else {
            std::string a = p + "self_attn.";
            if (li == TOP) {
                // the layer's query scale doubled: its norm's weight, kept as w, becomes 2 (1 + w) - 1
                if (!vec(f, a + "q_norm.weight", &L.qn, [](float w) { return 1.f + rbf((1.f + w) * 2.f - 1.f); })) return false;
            } else {
                if (!vec(f, a + "q_norm.weight", &L.qn, plus1)) return false;
            }
            if (!vec(f, a + "k_norm.weight", &L.kn, plus1)) return false;
        }
        if (li != TOP) {
            if (!vec(f, p + "post_attention_layernorm.weight", &L.n2, plus1)) return false;
            if (!stack(f, {all(p + "mlp.gate_proj.weight"), all(p + "mlp.up_proj.weight")}, &L.Wgu)) return false;
            if (!stack(f, {all(p + "mlp.down_proj.weight")}, &L.Wd)) return false;
        }
    }
    for (int j = 0; j < 32; j++) c->invf[j] = 1.0f / powf(10000000.0f, (float)(2 * j) / 64.0f);
    return true;
}

F2 *f2_open(const char *path) {
    F2 *c = new F2();
    c->prof = getenv("F2_PROF") != nullptr;
    if (cublasCreate(&c->cb) != CUBLAS_STATUS_SUCCESS || !load(c, path)) {
        delete c;
        return nullptr;
    }
    return c;
}

/* tail passes run with the projections of the file at path where it holds them (a safetensors file of the model's
   own names: some or all of the layers' attention projections), and the model's own everywhere else. A layer none
   of whose projections the file holds shares the model's, so the file costs the device only what it changes.
   Reading a shard keeps the model's own weights. 1, or 0 with the reason on stderr */
int f2_tail_weights(F2 *c, const char *path) {
    std::lock_guard<std::mutex> lock(c->one);
    if (c->tailed) return fail("the tail's weights are given once", 0);
    if (!c->tfile.open(path)) return fail("cannot read the tail's weights", 0);
    for (int li = 0; li < LAYERS; li++) {
        Layer &L = c->tlayer[li];
        L = c->layer[li];
        std::string p = "model.language_model.layers." + std::to_string(li) + (L.linear ? ".linear_attn." : ".self_attn.");
        Tensor t;
        bool any = false;
        for (const char *n : {"in_proj_qkv", "in_proj_z", "in_proj_b", "in_proj_a", "out_proj", "q_proj", "k_proj", "v_proj", "o_proj"})
            any = any || c->tfile.find(p + n + ".weight", t);
        if (!any) continue;
        L.Win = Mat();
        L.Wout = li == TOP ? L.Wout : Mat();
        if (!projections(c->file, &c->tfile, li, L)) return 0;
    }
    c->tailed = true;
    return 1;
}

void f2_close(F2 *c) { delete c; }
void f2_stop(F2 *c, int layer) { c->stop = layer; }

int f2_hidden(F2 *c, void *out, long bytes) {
    if (bytes > c->hidden) bytes = c->hidden;
    return cudaMemcpy(out, c->h.p, bytes, cudaMemcpyDeviceToHost) == cudaSuccess ? 0 : -1;
}

int f2_prof(F2 *c, const char ***names, const double **secs) {
    static double out[P_COUNT];
    memcpy(out, c->secs, sizeof out);
    memset(c->secs, 0, sizeof c->secs);
    *names = PNAMES;
    *secs = out;
    return P_COUNT;
}

static void lap(F2 *c, int part) {
    if (!c->prof) return;
    cudaDeviceSynchronize();
    double t = now();
    c->secs[part] += t - c->mark;
    c->mark = t;
}

/* y [rows][out] = x [rows][in] times W [out][in] transposed: in a pass (H)
   halves, summed in halves (GeForce Ampere's tensor cores sum halves at
   twice the rate of floats); in a prefill bf16 summed in floats, by the
   file's numbers, made again from the halves for the product */
static bool dense(F2 *c, const Mat &W, int out, int in, const bf16 *x, int rows, bf16 *y, bool H) {
    if (H) {
        const __half one = __float2half(1.f), zero = __float2half(0.f);
        BL(cublasGemmEx(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, out, rows, in, &one, W.w, CUDA_R_16F, in, x, CUDA_R_16F, in, &zero, y, CUDA_R_16F, out,
                        CUBLAS_COMPUTE_16F, CUBLAS_GEMM_DEFAULT));
        return true;
    }
    if (!room(c->Wb, W.n * 2)) return false;
    bf16 *Wb = (bf16 *)c->Wb.p;
    tobf_k<<<(unsigned)((W.n + 255) / 256), 256>>>(W.w, Wb, W.n);
    if (W.fixes) fix_k<<<(W.fixes + 255) / 256, 256>>>(W.at, W.was, W.fixes, Wb);
    const float one = 1, zero = 0;
    BL(cublasGemmEx(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, out, rows, in, &one, Wb, CUDA_R_16BF, in, x, CUDA_R_16BF, in, &zero, y,
                    CUDA_R_16BF, out, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT));
    return true;
}

/* a product of a shard's keys or values of one head, T tokens by 256, with
   the pass's rows: keys (the logits, out [rows][T] = in [rows][256] times
   the keys transposed) or values (out [rows][256] = in [rows][T] times the
   values). A kept state's int8 numbers were cast to bf16 at cast; a state
   of halves is multiplied where it lies, its rows step bytes apart */
static bool across(F2 *c, const F2State &st, const void *held, long step, const bf16 *cast, bool keys, int T, int rows, const bf16 *in,
                   bf16 *out) {
    const float one = 1, zero = 0;
    const bool half = st.kind == 1;
    const cudaDataType ty = half ? CUDA_R_16F : CUDA_R_16BF;
    const void *A = half ? held : (const void *)cast;
    const int lda = half ? (int)(step / 2) : HD;
    if (keys)
        BL(cublasGemmEx(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, T, rows, HD, &one, A, ty, lda, in, ty, HD, &zero, out, ty, T, CUBLAS_COMPUTE_32F,
                        CUBLAS_GEMM_DEFAULT));
    else
        BL(cublasGemmEx(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, HD, rows, T, &one, A, ty, lda, in, ty, T, &zero, out, ty, HD, CUBLAS_COMPUTE_32F,
                        CUBLAS_GEMM_DEFAULT));
    return true;
}

static bool tail(F2 *c, int B, const F2State *st, int N, const int *ids, const int *who, const int *at, int same, int K,
                 const int *lens, float *out, int most) {
    if (N > MAXN || N < 1 || B < 1) return fail("a pass of too many tokens, or of none", N);
    cudaGetLastError();  // an error an earlier call left (a pass that failed, a caller's own) is not this pass's
    c->mark = now();
    const size_t R = (size_t)B * N;
    const int each = NQ / NG, SG = B * NG, BH = B * LH;
    // ---- what the row's shape says, worked out on the host
    std::vector<int> start(N), src(N * KS), first(K, -1), rows, rfirst(K), rcount(K), blens(B), segT(SG), segoff(SG), castT(SG);
    int TM = 0, total = 0;  // the longest shard, and the tokens of all (shard, head)s
    for (int b = 0; b < B; b++) {
        if (st[b].kind != 0 && st[b].kind != 1) return fail("a state of an unknown kind", st[b].kind);
        blens[b] = st[b].len;
        TM = st[b].len > TM ? st[b].len : TM;
        for (int gq = 0; gq < NG; gq++) {
            segT[b * NG + gq] = st[b].len;
            castT[b * NG + gq] = st[b].kind == 0 ? st[b].len : 0;  // halves are multiplied where they lie
            segoff[b * NG + gq] = total;
            total += st[b].len;
        }
    }
    for (int n = 0; n < N; n++)
        if (who[n] >= 0 && first[who[n]] < 0) first[who[n]] = n;
    for (int n = 0; n < N; n++) {
        start[n] = n < same ? 0 : first[who[n]];
        for (int j = 0; j < KS; j++) {
            int place = at[n] - (KS - 1) + j;  // the place in the question's tail of the kernel's j-th input
            src[n * KS + j] = place < 0 ? KS - 1 + place : KS - 1 + (place < same ? place : first[who[n]] + place - same);
        }
    }
    std::vector<int> from(K + 1), to(K + 1);  // the runs of tokens the delta rule solves: the opening, then each question's own
    from[0] = 0, to[0] = same;
    for (int k = 0; k < K; k++) from[k + 1] = first[k] < 0 ? 0 : first[k], to[k + 1] = first[k] < 0 ? 0 : first[k] + lens[k] - same;
    std::vector<float> fl(R * 64 + K);  // cosines, sines, each question's share a token
    for (int k = 0; k < K; k++) {
        rfirst[k] = rows.size();
        for (int n = 0; n < N; n++)
            if ((who[n] == k || who[n] < 0) && at[n] >= 2) rows.push_back(n);
        rcount[k] = rows.size() - rfirst[k];
        fl[R * 64 + k] = 1.f / (float)(lens[k] - 2 > 1 ? lens[k] - 2 : 1);
    }
    for (int b = 0; b < B; b++)
        for (int n = 0; n < N; n++)
            for (int j = 0; j < 32; j++) {
                float ang = (float)(st[b].len + at[n]) * c->invf[j];
                fl[((size_t)b * N + n) * 32 + j] = rbf(cosf(ang));
                fl[R * 32 + ((size_t)b * N + n) * 32 + j] = rbf(sinf(ang));
            }
    std::vector<bf16> emb((size_t)N * HID);
    for (int n = 0; n < N; n++) memcpy(&emb[(size_t)n * HID], &c->embed[(size_t)ids[n] * HID], HID * 2);
    // the device's tables: ints, floats, and the states' pointers (and the steps of their rows)
    std::vector<int> ints;
    auto put = [&](const std::vector<int> &v) {
        size_t a = ints.size();
        ints.insert(ints.end(), v.begin(), v.end());
        return a;
    };
    size_t i_start = put(start), i_src = put(src), i_rows = put(rows), i_rfirst = put(rfirst), i_rcount = put(rcount),
           i_lens = put(blens), i_from = put(from), i_to = put(to), i_T = put(segT), i_cast = put(castT), i_off = put(segoff);
    for (int b = 0; b < B; b++) {  // the paragraphs' spans, [shards][most][2]
        size_t a = ints.size();
        ints.resize(a + (size_t)most * 2, 0);
        memcpy(&ints[a], st[b].span, (size_t)st[b].spans * 2 * 4);
    }
    size_t i_span = i_off + SG;
    // tables of B entries a layer (convolution states, recurrent states, their low-rank parts), then of SG entries
    enum { T_CONV = 0, T_REC = LAYERS, T_LEFT = 2 * LAYERS, T_RIGHT = 3 * LAYERS, T_REST = 4 * LAYERS, T_SCALE = 5 * LAYERS, T_K7S = 6 * LAYERS, T_K11S,
           T_V7S, T_K7, T_V7, T_K11, T_K7P, T_V7P, T_K11P, T_COUNT };
    std::vector<uint64_t> ptrs((size_t)T_K7S * B + (size_t)(T_COUNT - T_K7S) * SG);
    auto tab = [&](int t) { return t < T_K7S ? (size_t)t * B : (size_t)T_K7S * B + (size_t)(t - T_K7S) * SG; };
    for (int b = 0; b < B; b++) {
        for (int li = 0; li < LAYERS; li++) {
            ptrs[tab(T_CONV + li) + b] = (uint64_t)st[b].conv[li];
            ptrs[tab(T_REC + li) + b] = (uint64_t)st[b].rec[li];
            ptrs[tab(T_LEFT + li) + b] = (uint64_t)st[b].left[li], ptrs[tab(T_RIGHT + li) + b] = (uint64_t)st[b].right[li];
            ptrs[tab(T_REST + li) + b] = (uint64_t)st[b].rest[li], ptrs[tab(T_SCALE + li) + b] = (uint64_t)st[b].scale[li];
        }
        for (int gq = 0; gq < NG; gq++) {
            int sg = b * NG + gq;
            const bool half = st[b].kind == 1;  // no scales: the kernels tell a shard of halves by that
            ptrs[tab(T_K7S) + sg] = half ? 0 : (uint64_t)st[b].k7_scale[gq];
            ptrs[tab(T_K11S) + sg] = half ? 0 : (uint64_t)st[b].k11_scale[gq];
            ptrs[tab(T_V7S) + sg] = half ? 0 : (uint64_t)st[b].v7_scale[gq];
            ptrs[tab(T_K7) + sg] = (uint64_t)st[b].k7[gq];
            ptrs[tab(T_V7) + sg] = (uint64_t)st[b].v7[gq];
            ptrs[tab(T_K11) + sg] = (uint64_t)st[b].k11[gq];
            ptrs[tab(T_K7P) + sg] = (uint64_t)st[b].k7_step;
            ptrs[tab(T_V7P) + sg] = (uint64_t)st[b].v7_step;
            ptrs[tab(T_K11P) + sg] = (uint64_t)st[b].k11_step;
        }
    }
    if (!room(c->tab, ints.size() * 4) || !room(c->ptr, ptrs.size() * 8) || !room(c->sc, fl.size() * 4) || !room(c->emb, emb.size() * 2)) return false;
    CU(cudaMemcpy(c->tab.p, ints.data(), ints.size() * 4, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(c->ptr.p, ptrs.data(), ptrs.size() * 8, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(c->sc.p, fl.data(), fl.size() * 4, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(c->emb.p, emb.data(), emb.size() * 2, cudaMemcpyHostToDevice));
    const int *di = (int *)c->tab.p;
    const int *d_start = di + i_start, *d_src = di + i_src, *d_rows = di + i_rows, *d_rfirst = di + i_rfirst, *d_rcount = di + i_rcount,
              *d_lens = di + i_lens, *d_from = di + i_from, *d_to = di + i_to, *d_T = di + i_T, *d_cast = di + i_cast, *d_off = di + i_off, *d_span = di + i_span;
    const float *d_cs = (float *)c->sc.p, *d_sn = d_cs + R * 32, *d_share = d_cs + R * 64;
    const uint64_t *dp = (const uint64_t *)c->ptr.p;
#define PT(type, t) ((type)(dp + tab(t)))

    if (!room(c->h, R * HID * 2) || !room(c->x, R * HID * 2) || !room(c->o, R * HID * 2) || !room(c->lin, R * LIN * 2) ||
        !room(c->y, R * 2048 * 2) || !room(c->act, R * MLP * 2) || !room(c->X, R * LH * 2 * LD * 2) || !room(c->S, (size_t)BH * LD * LD * 2) ||
        !room(c->v, R * LH * LD * 4) || !room(c->out, R * LH * LD * 4) || !room(c->Rd, R * LH * 2 * LD * 4) || !room(c->beta, R * LH * 4) ||
        !room(c->g, R * LH * 4) || !room(c->cum, R * LH * 4) || !room(c->G, R * LH * 2 * N * 4) || !room(c->Qp, R * NQ * HD * 2) ||
        !room(c->Ko, R * NG * HD * 2) || !room(c->Qs, R * NQ * HD * 2) || !room(c->Q11, R * NG * HD * 2) || !room(c->Kb, (size_t)total * HD * 2) ||
        !room(c->Lb, (size_t)total * each * N * 2) || !room(c->Ya, R * NQ * HD * 2) || !room(c->wown, R * NQ * N * 4) ||
        !room(c->mass, (size_t)B * K * TM * 4) || !room(c->stat, (size_t)SG * N * 2 * 4) || !room(c->res, (size_t)B * K * most * 4))
        return false;
    bf16 *h = (bf16 *)c->h.p, *x = (bf16 *)c->x.p, *o = (bf16 *)c->o.p, *lin = (bf16 *)c->lin.p, *y = (bf16 *)c->y.p, *act = (bf16 *)c->act.p;
    __half *X = (__half *)c->X.p, *S = (__half *)c->S.p;
    bf16 *Qp = (bf16 *)c->Qp.p, *Ko = (bf16 *)c->Ko.p, *Qs = (bf16 *)c->Qs.p, *Kb = (bf16 *)c->Kb.p, *Lb = (bf16 *)c->Lb.p, *Ya = (bf16 *)c->Ya.p;
    c->hidden = R * HID * 2;
    c->rows = 0;
    lap(c, P_SETUP);

    const float one = 1, zero = 0;
    const float scaling = 0.0625f;  // 256 ** -0.5
    const dim3 castgrid(((size_t)TM * HD / 4 + 255) / 256, SG);
    const bf16 *add = nullptr;  // what the next norm sums into h first
    for (int li = 0; li < LAYERS; li++) {
        Layer &L = c->tailed ? c->tlayer[li] : c->layer[li];
        norm_k<<<R, 256>>>(h, add, li == 0 ? (const bf16 *)c->emb.p : nullptr, N, L.n1, x, true);
        lap(c, P_NORM);
        if (L.linear) {
            const int own = li > 0;  // layer 0 reads the embeddings: its input projection is one for all shards
            if (!dense(c, L.Win, LIN, HID, x, own ? R : N, lin, true)) return false;
            lap(c, P_GEMM);
            conv_k<<<R * LH, LD>>>(lin, own, PT(const bf16 *const *, li), st[0].conv_len, L.convw, d_src, N, L.negA, L.dtb, X, nullptr, nullptr,
                                   (float *)c->v.p, (float *)c->beta.p, (float *)c->g.p, N, true);
            lap(c, P_CONV);
            cum_k<<<(BH + 127) / 128, 128>>>((float *)c->g.p, N, same, d_start, (float *)c->cum.p, BH);
            state_k<<<((size_t)BH * LD * LD / 4 + 255) / 256, 256>>>(PT(const bf16 *const *, T_REC + li), PT(const int8_t *const *, T_LEFT + li),
                                                                 PT(const int8_t *const *, T_RIGHT + li), PT(const uint8_t *const *, T_REST + li),
                                                                 PT(const __half *const *, T_SCALE + li), c->rank, S, (size_t)BH * LD * LD);
            lap(c, P_CUM);
            BL(cublasGemmStridedBatchedEx(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, LD, 2 * N, LD, &one, S, CUDA_R_16F, LD, LD * LD, X, CUDA_R_16F, LD,
                                          2 * N * LD, &zero, c->Rd.p, CUDA_R_32F, LD, 2 * N * LD, BH, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT));
            BL(cublasGemmStridedBatchedEx(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, N, 2 * N, LD, &one, X, CUDA_R_16F, LD, 2 * N * LD, X, CUDA_R_16F, LD,
                                          2 * N * LD, &zero, c->G.p, CUDA_R_32F, N, 2 * N * N, BH, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT));
            lap(c, P_READS);
            tri_k<<<((size_t)BH * N * N + 255) / 256, 256>>>((float *)c->G.p, (float *)c->beta.p, (float *)c->cum.p, N, same, d_start, (size_t)BH * N * N);
            if (same)
                solve_k<<<dim3(BH, 1), LD>>>((float *)c->v.p, (float *)c->beta.p, (float *)c->cum.p, N, same, d_start, d_from, d_to,
                                             (float *)c->G.p, (float *)c->Rd.p, (float *)c->out.p);
            solve_k<<<dim3(BH, K), LD>>>((float *)c->v.p, (float *)c->beta.p, (float *)c->cum.p, N, same, d_start, d_from + 1, d_to + 1,
                                         (float *)c->G.p, (float *)c->Rd.p, (float *)c->out.p);
            lap(c, P_DELTA);
            gate_k<<<R * LH, LD>>>((float *)c->out.p, lin, own, N, L.gw, y, true);
            lap(c, P_GATE);
            if (!dense(c, L.Wout, HID, LH * LD, y, R, o, true)) return false;
            lap(c, P_GEMM);
        } else if (li != TOP) {
            const int LW = NQ * 2 * HD + 2 * NG * HD;
            if (!dense(c, L.Win, LW, HID, x, R, lin, true)) return false;
            lap(c, P_GEMM);
            qk_k<<<R * (NQ + NG), HD>>>(lin, LW, N, NQ, 2 * HD, NQ * 2 * HD, L.qn, L.kn, d_cs, d_sn, scaling, Qp, Ko,
                                        li == MID ? Qs : nullptr, PT(const float *const *, T_K7S), true);
            lap(c, P_QK);
            if (li == ALONE) {
                alone_k<<<R * NQ, HD>>>(Qp, Ko, lin, LW, N, same, d_start, scaling, y, true);
                lap(c, P_ALONE);
            } else {
                // the queries' product with each shard's keys, the softmax, the weights' product with its values
                const int rws = each * N;
                cast_k<<<castgrid, 256>>>(PT(const int8_t *const *, T_K7), PT(const long *, T_K7P), d_cast, d_off, Kb);
                lap(c, P_CAST);
                for (int sg = 0; sg < SG; sg++)
                    if (!across(c, st[sg / NG], st[sg / NG].k7[sg % NG], st[sg / NG].k7_step, Kb + (size_t)segoff[sg] * HD, true, segT[sg], rws,
                                Qs + (size_t)sg * rws * HD, Lb + (size_t)segoff[sg] * rws))
                        return false;
                lap(c, P_AGEMM);
                soft_k<<<dim3(rws, SG), HD>>>(Lb, d_T, d_off, PT(const float *const *, T_V7S), Qp, Ko, N, same, d_start, scaling, (float *)c->wown.p);
                lap(c, P_SOFT);
                cast_k<<<castgrid, 256>>>(PT(const int8_t *const *, T_V7), PT(const long *, T_V7P), d_cast, d_off, Kb);
                lap(c, P_CAST);
                for (int sg = 0; sg < SG; sg++)
                    if (!across(c, st[sg / NG], st[sg / NG].v7[sg % NG], st[sg / NG].v7_step, Kb + (size_t)segoff[sg] * HD, false, segT[sg], rws,
                                Lb + (size_t)segoff[sg] * rws, Ya + (size_t)sg * rws * HD))
                        return false;
                lap(c, P_AGEMM);
                comb_k<<<SG * rws, HD>>>(Ya, PT(const float *const *, T_V7S), (float *)c->wown.p, lin, LW, N, same, d_start, y, true);
                lap(c, P_COMB);
            }
            if (!dense(c, L.Wout, HID, NQ * HD, y, R, o, true)) return false;
            lap(c, P_GEMM);
        } else {
            // layer 11: the weights of the two heads that are read, summed over each paragraph's tokens
            const int LW = 2 * HD + NG * HD;
            if (!dense(c, L.Win, LW, HID, x, R, lin, true)) return false;
            lap(c, P_GEMM);
            qk_k<<<R * (NG + NG), HD>>>(lin, LW, N, NG, HD, 2 * HD, L.qn, L.kn, d_cs, d_sn, scaling, (bf16 *)c->Q11.p, Ko, Qs, PT(const float *const *, T_K11S), true);
            lap(c, P_QK);
            cast_k<<<castgrid, 256>>>(PT(const int8_t *const *, T_K11), PT(const long *, T_K11P), d_cast, d_off, Kb);
            lap(c, P_CAST);
            for (int sg = 0; sg < SG; sg++)
                if (!across(c, st[sg / NG], st[sg / NG].k11[sg % NG], st[sg / NG].k11_step, Kb + (size_t)segoff[sg] * HD, true, segT[sg], N,
                            Qs + (size_t)sg * N * HD, Lb + (size_t)segoff[sg] * N))
                    return false;
            lap(c, P_AGEMM);
            stat_k<<<dim3(N, SG), HD>>>(Lb, d_T, d_off, PT(const float *const *, T_K11S), (bf16 *)c->Q11.p, Ko, N, same, d_start, scaling, (float *)c->stat.p);
            mass_k<<<dim3(((size_t)K * TM + 255) / 256, B), 256>>>(Lb, d_T, d_off, PT(const float *const *, T_K11S), (float *)c->stat.p, d_rows, d_rfirst, d_rcount, d_share, K, N,
                                                                  (float *)c->mass.p, TM);
            lap(c, P_READ);
            break;
        }
        if (c->stop == li) {  // the attention's output summed in, the MLP left out
            norm_k<<<R, 256>>>(h, o, nullptr, N, L.n1, nullptr, true);
            CU(cudaDeviceSynchronize());
            return true;
        }
        norm_k<<<R, 256>>>(h, o, nullptr, N, L.n2, x, true);
        lap(c, P_NORM);
        if (!dense(c, L.Wgu, 2 * MLP, HID, x, R, lin, true)) return false;
        lap(c, P_GEMM);
        swiglu_k<<<(R * MLP + 255) / 256, 256>>>(lin, act, R * MLP, true);
        lap(c, P_MLP);
        if (!dense(c, L.Wd, HID, MLP, act, R, o, true)) return false;
        lap(c, P_GEMM);
        add = o;
        if (c->stop == li + 100) {  // the whole layer
            norm_k<<<R, 256>>>(h, o, nullptr, N, L.n1, nullptr, true);
            CU(cudaDeviceSynchronize());
            return true;
        }
    }
    span_k<<<((size_t)B * K * most + 255) / 256, 256>>>((float *)c->mass.p, TM, d_span, d_lens, B, K, most, (float *)c->res.p);
    CU(cudaMemcpy(out, c->res.p, (size_t)B * K * most * 4, cudaMemcpyDeviceToHost));
    CU(cudaGetLastError());
    c->rows = R;
    lap(c, P_OUT);
    return true;
#undef PT
}

long f2_queries(F2 *c, void *q7, void *q11, long rows) {
    std::lock_guard<std::mutex> lock(c->one);
    if (rows != (long)c->rows || !rows) return -1;
    if (cudaMemcpy(q7, c->Qp.p, (size_t)rows * NQ * HD * 2, cudaMemcpyDeviceToHost) != cudaSuccess ||
        cudaMemcpy(q11, c->Q11.p, (size_t)rows * NG * HD * 2, cudaMemcpyDeviceToHost) != cudaSuccess)
        return -1;
    return rows;
}

static bool unpack(F2 *c, const F2Packed *p) {
    if (!c->K) return fail("a state coded by a book, and no book", 0);
    cudaGetLastError();
    const int T = p->tokens, K = c->K;
    const size_t n = (size_t)T * 1536;
    if (!room(c->C, (size_t)T * K * 2) || (p->kept && !room(c->Y, n * 2)) || !room(c->us, 4 * 256 * 4 + 7 * LAYERS * 8)) return false;
    __half *C = (__half *)c->C.p, *y = (__half *)(p->kept ? c->Y.p : p->y);
    coef_k<<<T, 256, c->bytes>>>((const uint8_t *)p->joint, c->bytes, c->bin, K, C);
    lap(c, P_UCOEF);
    // rows [T][1536] = coefficients [T][K] times the book's [K][1536], the sums in half precision: the card's tensor
    // cores sum halves twice as fast as floats, and the rows are halves either way. It moves a shard's scores by about
    // a hundredth of its largest at the median, half what a pass of another shape moves them
    const __half one16 = __float2half(1.f), zero16 = __float2half(0.f);
    BL(cublasGemmEx(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, 1536, T, K, &one16, c->back, CUDA_R_16F, 1536, C, CUDA_R_16F, K, &zero16, y, CUDA_R_16F, 1536,
                    CUBLAS_COMPUTE_16F, CUBLAS_GEMM_DEFAULT));
    lap(c, P_UGEMM);
    rows_k<<<T, 256>>>(y, c->mean, (const __half *)p->rms, p->cos, p->sin, T);
    if (p->exact)
        exact_k<<<((size_t)p->exact * 1536 + 255) / 256, 256>>>(y, p->at, (const __half *)p->rows, (const __half *)p->rms, p->cos, p->sin, T,
                                                                  (size_t)p->exact * 1536);
    lap(c, P_UROWS);
    if (p->kept) {
        float *ks = (float *)c->us.p;  // the keys' scales, [4][256]
        kscale_k<<<4 * 256, 256>>>(y, T, ks);
        vscale_k<<<(size_t)T * 2, 256>>>(y, T, p->v7_scale);
        int8_k<<<(n + 255) / 256, 256>>>(y, T, ks, p->v7_scale, (int8_t *)p->k7, (int8_t *)p->v7, (int8_t *)p->k11, n);
        CU(cudaMemcpyAsync(p->k7_scale, ks, 2 * 256 * 4, cudaMemcpyDeviceToDevice));
        CU(cudaMemcpyAsync(p->k11_scale, ks + 2 * 256, 2 * 256 * 4, cudaMemcpyDeviceToDevice));
        lap(c, P_UINT8);
    }
    CU(cudaStreamSynchronize(0));
    CU(cudaGetLastError());
    return true;
}

/* device memory held for one call */
struct Held {
    std::vector<std::pair<void *, size_t>> all;
    ~Held() {
        for (auto &p : all) dfree(p.first, p.second);
    }
    void *get(size_t bytes, bool zero = false) {
        void *p = nullptr;
        if (dalloc_hard(&p, bytes) != cudaSuccess) return nullptr;
        all.push_back({p, bytes});
        if (zero) cudaMemsetAsync(p, 0, bytes);
        return p;
    }
};

#define RUN 1024  // the tokens of a shard whose attention over the shard is worked out together
#define STRETCH 4096  // the tokens of a shard the delta rule takes at once: whole chunks

/* A shard's prompt run through the layers, the whole of it a layer at a
   time (the model's own forward takes it in runs of tokens with a cache
   between; what a token comes to is the same, since it sees only what is
   before it). The delta rule takes it STRETCH tokens at a time, from the
   state and the convolution's inputs the tokens before left: its numbers are
   48 kB a token, and held for the whole shard at once they were half of the
   call's memory. That is the call's own and is given back at its end. The
   dense products take the shard whole: how the library rounds one depends on
   its rows, and so a state would on where the stretches end */
static bool prefill(F2 *c, const F2Fill *f) {
    const int T = f->tokens, each = NQ / NG, most = T < STRETCH ? (T + CH - 1) / CH * CH : STRETCH;
    if (T < 1) return fail("a shard of no tokens", T);
    cudaGetLastError();
    c->mark = now();
    Held m;
    const size_t HT = (size_t)LH * most;
    // the row's shape: the embeddings, the rotary angles of places 0.., each token's convolution inputs
    std::vector<bf16> emb((size_t)T * HID);
    std::vector<float> fl((size_t)T * 64);
    std::vector<int> src((size_t)most * KS);
    for (int t = 0; t < T; t++) {
        memcpy(&emb[(size_t)t * HID], &c->embed[(size_t)f->ids[t] * HID], HID * 2);
        for (int j = 0; j < 32; j++) {
            float ang = (float)t * c->invf[j];
            fl[(size_t)t * 32 + j] = rbf(cosf(ang));
            fl[((size_t)T + t) * 32 + j] = rbf(sinf(ang));
        }
    }
    for (int i = 0; i < most * KS; i++) src[i] = i / KS + i % KS;  // KS - 1 + (t - (KS - 1) + j): below KS - 1, before the stretch
    bf16 *d_emb = (bf16 *)m.get(emb.size() * 2), *before = (bf16 *)m.get((size_t)LQKV * CW * 2);
    float *d_cs = (float *)m.get(fl.size() * 4);
    int *d_src = (int *)m.get(src.size() * 4);
    const bf16 **tab = (const bf16 **)m.get(8);
    bf16 *h = (bf16 *)m.get((size_t)T * HID * 2), *x = (bf16 *)m.get((size_t)T * HID * 2), *o = (bf16 *)m.get((size_t)T * HID * 2),
         *lin = (bf16 *)m.get((size_t)T * LIN * 2), *y = (bf16 *)m.get((size_t)T * 2048 * 2),
         *act = (bf16 *)m.get((size_t)T * MLP * 2);
    float *q = (float *)m.get(HT * LD * 4, true), *k = (float *)m.get(HT * LD * 4, true), *v = (float *)m.get(HT * LD * 4, true),
          *kq = (float *)m.get(HT * 2 * LD * 4), *say = (float *)m.get(HT * 2 * LD * 4), *beta = (float *)m.get(HT * 4), *g = (float *)m.get(HT * 4),
          *cum = (float *)m.get(HT * 4), *U = (float *)m.get(HT * CH * 4), *I = (float *)m.get(HT * CH * 4);
    bf16 *Qp = (bf16 *)m.get((size_t)T * NQ * HD * 2), *Ko = (bf16 *)m.get((size_t)T * NG * HD * 2), *Qr = (bf16 *)m.get((size_t)each * RUN * HD * 2),
         *Lb = (bf16 *)m.get((size_t)each * RUN * T * 2), *Ya = (bf16 *)m.get((size_t)each * RUN * HD * 2);
    if (!d_emb || !before || !d_cs || !d_src || !tab || !h || !x || !o || !lin || !y || !act || !q || !k || !v || !kq || !say || !beta || !g ||
        !cum || !U || !I || !Qp || !Ko || !Qr || !Lb || !Ya)
        return fail("out of memory for a prefill", T);
    CU(cudaMemcpy(d_emb, emb.data(), emb.size() * 2, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(d_cs, fl.data(), fl.size() * 4, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(d_src, src.data(), src.size() * 4, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(tab, &before, 8, cudaMemcpyHostToDevice));
    const float *d_sn = d_cs + (size_t)T * 32;
    const float one = 1, zero = 0, scaling = 0.0625f;
    const bf16 *add = nullptr;
    lap(c, P_FREST);
    for (int li = 0; li < LAYERS; li++) {
        Layer &L = c->layer[li];
        norm_k<<<T, 256>>>(h, add, li == 0 ? d_emb : nullptr, T, L.n1, x, false);
        lap(c, P_FREST);
        if (L.linear) {
            if (!dense(c, L.Win, LIN, HID, x, T, lin, false)) return false;
            lap(c, P_FDENSE);
            // the state and the convolution's inputs as they stand before the shard, then after each stretch of it
            float *S = f->rec[li];
            bf16 *conv = (bf16 *)f->conv[li];
            CU(cudaMemsetAsync(S, 0, (size_t)LH * LD * LD * 4));
            CU(cudaMemsetAsync(before, 0, (size_t)LQKV * CW * 2));
            for (int t0 = 0; t0 < T; t0 += STRETCH) {
                const int n = T - t0 < STRETCH ? T - t0 : STRETCH, NC = (n + CH - 1) / CH, TP = NC * CH;
                const bf16 *in = lin + (size_t)t0 * LIN;
                CU(cudaMemsetAsync(beta, 0, (size_t)LH * TP * 4));  // the last chunk's places past the shard write nothing and decay nothing
                CU(cudaMemsetAsync(g, 0, (size_t)LH * TP * 4));
                conv_k<<<(size_t)n * LH, LD>>>(in, 1, tab, CW, L.convw, d_src, n, L.negA, L.dtb, nullptr, q, k, v, beta, g, TP, false);
                ptaps_k<<<(LQKV * CW + 255) / 256, 256>>>(in, n, before, conv);
                CU(cudaMemcpyAsync(before, conv, (size_t)LQKV * CW * 2, cudaMemcpyDeviceToDevice));
                lap(c, P_FREST);
                // every chunk's own part: the decays, the two triangles, the system solved
                pcum_k<<<(LH * NC + 255) / 256, 256>>>(g, cum, (size_t)LH * NC);
                BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, CH, CH, LD, &one, k, LD, CH * LD, k, LD, CH * LD, &zero, U, CH, CH * CH, LH * NC));
                BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, CH, CH, LD, &one, k, LD, CH * LD, q, LD, CH * LD, &zero, I, CH, CH * CH, LH * NC));
                ptri_k<<<((size_t)LH * TP * CH + 255) / 256, 256>>>(U, I, beta, cum, (size_t)LH * TP * CH);
                psolve_k<<<LH * NC, LD>>>(U, k, v, beta, cum, kq);
                pdecay_k<<<((size_t)LH * TP * LD + 255) / 256, 256>>>(q, k, cum, kq, (size_t)LH * TP * LD);
                // the chunks in turn, each from the state the one before left: what it says to the chunk's keys and queries (kq
                // to say), the state decayed, and what the tokens write added to it
                for (int ch = 0; ch < NC; ch++) {
                    const size_t at = (size_t)ch * CH * LD;
                    BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, LD, 2 * CH, LD, &one, S, LD, LD * LD, kq + 2 * at, LD,
                                                 (long long)TP * 2 * LD, &zero, say + 2 * at, LD, (long long)TP * 2 * LD, LH));
                    pstep_k<<<((size_t)LH * CH * LD + (size_t)LH * LD * LD + 255) / 256, 256>>>(v, say, S, cum, ch, TP);
                    BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_N, CUBLAS_OP_T, LD, LD, CH, &one, v + at, LD, (long long)TP * LD, k + at, LD,
                                                 (long long)TP * LD, &one, S, LD, LD * LD, LH));
                }
                // and what a chunk's tokens up to a query's own write says to it, every chunk at once
                BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, LD, CH, CH, &one, v, LD, CH * LD, I, CH, CH * CH, &one, say + CH * LD, LD,
                                             2 * CH * LD, LH * NC));
                lap(c, P_FDELTA);
                pgate_k<<<(size_t)n * LH, LD>>>(say, TP, in, L.gw, y + (size_t)t0 * LH * LD);
                lap(c, P_FREST);
            }
            if (!dense(c, L.Wout, HID, LH * LD, y, T, o, false)) return false;
            lap(c, P_FDENSE);
        } else if (li != TOP) {
            const int LW = NQ * 2 * HD + 2 * NG * HD, vcol = NQ * 2 * HD + NG * HD;
            if (!dense(c, L.Win, LW, HID, x, T, lin, false)) return false;
            lap(c, P_FDENSE);
            qk_k<<<(size_t)T * (NQ + NG), HD>>>(lin, LW, T, NQ, 2 * HD, NQ * 2 * HD, L.qn, L.kn, d_cs, d_sn, scaling, Qp, Ko, nullptr, nullptr, false);
            for (int gq = 0; gq < NG; gq++)
                for (int r0 = 0; r0 < T; r0 += RUN) {
                    const int rows = T - r0 < RUN ? T - r0 : RUN, keys = r0 + rows, qr = each * rows;
                    prows_k<<<((size_t)qr * HD + 255) / 256, 256>>>(Qp, gq, r0, rows, scaling, Qr);
                    BL(cublasGemmEx(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, keys, qr, HD, &one, Ko + gq * HD, CUDA_R_16BF, NG * HD, Qr, CUDA_R_16BF, HD, &zero, Lb,
                                    CUDA_R_16BF, keys, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT));
                    causal_k<<<qr, HD>>>(Lb, keys, r0, rows);
                    BL(cublasGemmEx(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, HD, qr, keys, &one, lin + vcol + gq * HD, CUDA_R_16BF, LW, Lb, CUDA_R_16BF, keys, &zero,
                                    Ya, CUDA_R_16BF, HD, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT));
                    pcomb_k<<<((size_t)qr * HD + 255) / 256, 256>>>(Ya, lin, LW, gq, r0, rows, y);
                }
            if (li == MID) {
                CU(cudaMemcpyAsync(f->k7, Ko, (size_t)T * NG * HD * 2, cudaMemcpyDeviceToDevice));
                pcols_k<<<((size_t)T * NG * HD + 255) / 256, 256>>>(lin, LW, vcol, NG * HD, (bf16 *)f->v7, (size_t)T * NG * HD);
            }
            lap(c, P_FATT);
            if (!dense(c, L.Wout, HID, NQ * HD, y, T, o, false)) return false;
            lap(c, P_FDENSE);
        } else {
            // layer 11: its keys alone
            const int LW = 2 * HD + NG * HD;
            if (!dense(c, L.Win, LW, HID, x, T, lin, false)) return false;
            qk_k<<<(size_t)T * (NG + NG), HD>>>(lin, LW, T, NG, HD, 2 * HD, L.qn, L.kn, d_cs, d_sn, scaling, Qp, (bf16 *)f->k11, nullptr, nullptr, false);
            lap(c, P_FDENSE);
            break;
        }
        norm_k<<<T, 256>>>(h, o, nullptr, T, L.n2, x, false);
        lap(c, P_FREST);
        if (!dense(c, L.Wgu, 2 * MLP, HID, x, T, lin, false)) return false;
        swiglu_k<<<((size_t)T * MLP + 255) / 256, 256>>>(lin, act, (size_t)T * MLP, false);
        if (!dense(c, L.Wd, HID, MLP, act, T, o, false)) return false;
        lap(c, P_FDENSE);
        add = o;
    }
    CU(cudaStreamSynchronize(0));
    CU(cudaGetLastError());
    lap(c, P_FREST);
    return true;
}

int f2_abi(void) { return F2_ABI; }

// four sums side by side, each taking a word of every 32 bytes by steps that lose nothing (XXH64's): the words of a
// sum's column are told apart by their places, and a processor does the four at once
unsigned long f2_sum(const void *blob, long bytes) {
    const uint64_t P = 0x9E3779B185EBCA87ull, Q = 0xC2B2AE3D27D4EB4Full;
    uint64_t sum[4] = {P, Q, P ^ Q, P + Q}, all = (uint64_t)bytes;
    auto turned = [](uint64_t x, int by) { return x << by | x >> (64 - by); };
    for (long at = 0; at < bytes; at += 32) {
        uint64_t word[4] = {0, 0, 0, 0};
        memcpy(word, (const char *)blob + at, bytes - at < 32 ? bytes - at : 32);
        if (at == offsetof(F2Head, sum) / 32 * 32) word[offsetof(F2Head, sum) % 32 / 8] = 0;
        for (int i = 0; i < 4; i++) sum[i] = turned(sum[i] + word[i] * Q, 31) * P;
    }
    for (int i = 0; i < 4; i++) all = turned(all ^ sum[i], 27) * P + Q;
    return all ? all : 1;
}


// ---------------------------------------------------------------- the book

static uint16_t tohalf(float f) {  // to nearest, ties to even, on the host
    uint32_t x;
    memcpy(&x, &f, 4);
    uint32_t sign = (x >> 16) & 0x8000u, man = x & 0x7fffffu;
    int e = (int)((x >> 23) & 0xff);
    if (e == 0xff) return (uint16_t)(sign | 0x7c00u | (man ? 0x200u : 0));
    e = e - 127 + 15;
    if (e >= 31) return (uint16_t)(sign | 0x7c00u);
    if (e <= 0) {
        if (e < -10) return (uint16_t)sign;
        man |= 0x800000u;
        int shift = 14 - e;
        uint32_t h = man >> shift, rem = man & ((1u << shift) - 1), mid = 1u << (shift - 1);
        if (rem > mid || (rem == mid && (h & 1))) h++;
        return (uint16_t)(sign | h);
    }
    uint32_t h = ((uint32_t)e << 10) | (man >> 13), rem = man & 0x1fffu;
    if (rem > 0x1000u || (rem == 0x1000u && (h & 1))) h++;
    return (uint16_t)(sign | h);
}

template <class T> static bool upload(T **out, const std::vector<T> &v) {
    dfree(*out, 0);
    *out = nullptr;
    CU(dalloc((void **)out, v.size() * sizeof(T)));
    CU(cudaMemcpy(*out, v.data(), v.size() * sizeof(T), cudaMemcpyHostToDevice));
    return true;
}

int f2_book(F2 *c, int K, const float *mean, const float *fwd, const float *inv, const unsigned char *widths, const float *step, float exact,
            int rank, int resid) {
    std::lock_guard<std::mutex> lock(c->one);
    auto book = [&]() -> bool {
        if (resid != 4 || rank < 1 || rank + 8 > LD || K < 1) return fail("a book whose recurrent states are not kept as a rank and four bits", resid);
        // where each coefficient's bin lies in a token's bytes: the bins end to end, the widest first
        std::vector<Bin> bins(K);
        std::vector<int> fb(K);
        std::vector<float> halfw(K);
        int at = 0;
        for (int k = 0; k < K; k++) {
            int w = widths[k];
            if (w < 1 || w > 8 || (k && w > widths[k - 1])) return fail("a book whose widths are not 8 to 1 bits, falling", w);
            fb[k] = at;
            halfw[k] = (float)(1 << (w - 1));
            uint16_t hs = tohalf(step[k] / 2);
            bins[k].lo = at / 8, bins[k].shift = (short)(at % 8), bins[k].mask2 = (short)(2 * ((1 << w) - 1)), bins[k].odd = (short)((1 << w) - 1);
            memcpy(&bins[k].halfstep, &hs, 2);
            at += w;
        }
        const int bytes = (at + 7) / 8;
        std::vector<int> first(bytes + 1, K);  // each byte's first coefficient
        for (int k = K - 1; k >= 0; k--)
            for (int b = fb[k] / 8; b <= (fb[k] + widths[k] - 1) / 8; b++) first[b] = k;
        std::vector<uint16_t> back((size_t)K * 1536), meanh(1536);
        for (int k = 0; k < K; k++)
            for (int d = 0; d < 1536; d++) back[(size_t)k * 1536 + d] = tohalf(inv[(size_t)d * K + k]);
        for (int d = 0; d < 1536; d++) meanh[d] = tohalf(mean[d]);
        // the directions a recurrent state's leading subspace is found from: fixed, so that a state packs the same way twice
        std::vector<float> probe((size_t)LD * (rank + 8));
        uint64_t seed = 0x9e3779b97f4a7c15ull;
        auto unit = [&]() {
            seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
            return ((seed >> 11) + 0.5) / 9007199254740992.0;
        };
        for (float &x : probe) x = (float)(sqrt(-2.0 * log(unit())) * cos(6.283185307179586 * unit()));
        c->K = 0;
        if (!upload(&c->bin, bins) || !upload((uint16_t **)&c->back, back) || !upload((uint16_t **)&c->mean, meanh) ||
            !upload(&c->fwd, std::vector<float>(fwd, fwd + (size_t)K * 1536)) || !upload(&c->mean32, std::vector<float>(mean, mean + 1536)) ||
            !upload(&c->step, std::vector<float>(step, step + K)) || !upload(&c->halfw, halfw) || !upload(&c->firstbit, fb) ||
            !upload(&c->bytefirst, first) || !upload(&c->probe, probe))
            return false;
        c->K = K, c->bytes = bytes, c->rank = rank, c->exact = exact;
        return true;
    };
    return book() ? 0 : -1;
}

int f2_book_bytes(F2 *c) { return c->K ? c->bytes : 0; }

/* the cosines and sines of the rotary angles at places 0.., [places][64]: 32 frequencies, said twice. A thread a number */
__global__ void angle_k(float *cs, float *sn, const float *invf, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    float a = __fmul_rn((float)(i / 64), invf[i % 32]);
    cs[i] = cosf(a);
    sn[i] = sinf(a);
}

static bool angles(F2 *c, int T) {
    if (c->angles >= T) return true;
    const int n = T > 32768 ? T : 32768;
    if (!room(c->cosb, (size_t)n * 64 * 4) || !room(c->sinb, (size_t)n * 64 * 4)) return false;
    float *invf;
    CU(dalloc_hard((void **)&invf, 32 * 4));
    CU(cudaMemcpy(invf, c->invf, 32 * 4, cudaMemcpyHostToDevice));
    angle_k<<<((size_t)n * 64 + 255) / 256, 256>>>((float *)c->cosb.p, (float *)c->sinb.p, invf, (size_t)n * 64);
    CU(cudaDeviceSynchronize());
    dfree(invf, 32 * 4);
    c->angles = n;
    return true;
}

// ---------------------------------------------------------------- a packed state's parts, and an unpacked state's

static const int LINEAR[9] = {0, 1, 2, 4, 5, 6, 8, 9, 10};  // the linear-attention layers
static size_t pad8(size_t n) { return (n + 7) & ~(size_t)7; }

struct Parts {
    size_t ids, span, tail, null, joint, at, rows, rms, left[9], right[9], scale[9], conv[9], rlen[9], rtab[9], rans;
    size_t k7, v7, k11, k7s, v7s, k11s, rec[9], end;
};

/* the recurrent rest's code (rANS, a byte at a time): a layer's table is the
   16 codes' frequencies out of RM (u16 [16]) and then the bytes its rows' codes
   take (u32); a row's code is its 128 codes, the first first, each byte
   ahead of the ones decoding reads after it */
#define RM_BITS 12
#define RM (1u << RM_BITS)
#define RL (1u << 23)  // the decoder's state stays at or above this
#define RTAB 40        // a table's bytes
#define ROWS (LH * LD)  // a layer's rows

static Parts parts(const F2Head &h) {
    Parts p;
    memset(&p, 0, sizeof p);
    size_t at = sizeof(F2Head);
    auto take = [&](size_t bytes) {
        size_t a = at;
        at = pad8(at + bytes);
        return a;
    };
    const size_t T = h.tokens;
    p.ids = take(T * 4), p.span = take((size_t)h.spans * 8), p.tail = take(h.tail), p.null = take((size_t)h.null * 4);
    if (h.kind == 1) {
        p.joint = take(T * h.bytes), p.at = take((size_t)h.exact * 4), p.rows = take((size_t)h.exact * 1536 * 2), p.rms = take(2 * T * 2);
        for (int l = 0; l < 9; l++) {
            p.left[l] = take((size_t)LH * LD * h.rank), p.right[l] = take((size_t)LH * h.rank * LD + (size_t)LH * h.rank * 4);
            p.scale[l] = take((size_t)LH * LD * 2), p.conv[l] = take((size_t)LQKV * h.conv * 2), p.rlen[l] = take(ROWS), p.rtab[l] = take(RTAB);
        }
        p.rans = take(h.rans);
    } else {
        p.k7 = take(T * 512), p.v7 = take(T * 512), p.k11 = take(T * 512);
        p.k7s = take(512 * 4), p.v7s = take(2 * T * 4), p.k11s = take(512 * 4);
        for (int l = 0; l < 9; l++) p.rec[l] = take((size_t)LH * LD * LD * 2), p.conv[l] = take((size_t)LQKV * h.conv * 2);
    }
    p.end = at;
    return p;
}

static bool sound(const F2Head &h) {
    return !memcmp(h.magic, "F2STATE3", 8) && (h.kind == 0 || h.kind == 1) && h.tokens > 0 && h.spans >= 0 && h.exact >= 0 && h.conv == CW &&
           h.tail >= 0 && h.null >= 0 && h.rans >= 0 && (h.kind == 0 || (h.bytes > 0 && h.rank > 0));
}

long f2_packed_bytes(const F2Head *h) { return sound(*h) ? (long)parts(*h).end : -1; }

/* an unpacked state's one block on the device: to keep, the three as int8
   and their scales; else the rows in halves; then the layers' recurrent and
   convolution states */
struct Lay {
    size_t k7, v7, k11, k7s, v7s, k11s, y, rec[9], conv[9], low, left[9], right[9], rest[9], scale[9], end;
};

static Lay lay(const F2Head &h, bool int8) {
    Lay l;
    memset(&l, 0, sizeof l);
    size_t at = 0;
    auto take = [&](size_t bytes) {
        size_t a = at;
        at = pad8(at + bytes);
        return a;
    };
    const size_t T = h.tokens;
    if (int8) l.k7 = take(T * 512), l.v7 = take(T * 512), l.k11 = take(T * 512), l.k7s = take(512 * 4), l.v7s = take(2 * T * 4), l.k11s = take(512 * 4);
    else l.y = take(T * 1536 * 2);
    if (h.kind == 1) {  // the packed state's recurrent parts and convolution states, copied as they lie there, in one piece; the rests decoded
        const Parts p = parts(h);
        l.low = take(p.rans - p.left[0]);
        for (int i = 0; i < 9; i++)
            l.left[i] = l.low + p.left[i] - p.left[0], l.right[i] = l.low + p.right[i] - p.left[0], l.scale[i] = l.low + p.scale[i] - p.left[0],
            l.conv[i] = l.low + p.conv[i] - p.left[0], l.rest[i] = take((size_t)ROWS * (LD / 2));
    } else
        for (int i = 0; i < 9; i++) l.rec[i] = take((size_t)LH * LD * LD * 2), l.conv[i] = take((size_t)LQKV * h.conv * 2);
    l.end = at;
    return l;
}

long f2_unpacked_bytes(const F2Head *h, int keep) { return sound(*h) ? (long)lay(*h, keep || h->kind == 0).end : -1; }

/* where a staged state's rests are and where they go decoded */
struct Rans {
    const uint8_t *lens[9], *tab[9], *data;
    uint8_t *out[9];
};

/* a head's rows' rests decoded, a block a (layer, head) and a thread a row:
   where the head's codes start (the layer's after the earlier layers', and
   its earlier rows' lengths summed), its rows' places by a scan of their
   lengths, each row's 128 codes in turn into today's form, four bits a
   code, two a byte, the low half first */
__global__ void rans_k(Rans a) {
    __shared__ unsigned sum[LD];
    __shared__ unsigned short freq[16], cum[17];
    __shared__ unsigned char sym[RM];
    __shared__ size_t base;
    const int L = blockIdx.x / LH, hd = blockIdx.x % LH, t = threadIdx.x;
    if (t < 16) freq[t] = ((const unsigned short *)a.tab[L])[t];
    unsigned before = 0;  // the lengths of the layer's rows before this head's, a share a thread
    for (int r = t; r < hd * LD; r += LD) before += a.lens[L][r];
    sum[t] = before;
    __syncthreads();
    for (int d = LD / 2; d > 0; d >>= 1) {
        if (t < d) sum[t] += sum[t + d];
        __syncthreads();
    }
    if (t == 0) {
        size_t b = sum[0];
        for (int i = 0; i < L; i++) b += *(const uint32_t *)(a.tab[i] + 32);
        base = b;
        cum[0] = 0;
        for (int i = 0; i < 16; i++) cum[i + 1] = cum[i] + freq[i];
    }
    __syncthreads();
    const int row = hd * LD + t;
    const unsigned len = a.lens[L][row];
    sum[t] = len;
    __syncthreads();
    for (int d = 1; d < LD; d <<= 1) {  // inclusive scan of the head's rows' lengths
        unsigned x = t >= d ? sum[t - d] : 0;
        __syncthreads();
        sum[t] += x;
        __syncthreads();
    }
    for (int slot = t; slot < RM; slot += LD) {
        int k = 0;
        while (cum[k + 1] <= slot) k++;
        sym[slot] = (unsigned char)k;
    }
    __syncthreads();
    const uint8_t *p = a.data + base + sum[t] - len;
    uint32_t x = (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
    p += 4;
    uint8_t *o = a.out[L] + (size_t)row * (LD / 2);
    unsigned lo = 0;
    for (int j = 0; j < LD; j++) {
        const unsigned slot = x & (RM - 1), k = sym[slot];
        x = freq[k] * (x >> RM_BITS) + slot - cum[k];
        while (x < RL) x = x << 8 | *p++;
        if (j & 1) o[j >> 1] = (uint8_t)(lo | k << 4);
        else lo = k;
    }
}

/* a layer's rests coded (on the host): rest [ROWS][LD / 2] in today's form;
   the table (RTAB bytes), each row's length and the rows' codes one after
   another to out. The frequencies are the codes' counts scaled to RM, every
   code that occurs at least 1 */
static void rans_code(const uint8_t *rest, uint8_t *tab, uint8_t *lens, std::vector<uint8_t> &out) {
    long count[16] = {0};
    for (size_t i = 0; i < (size_t)ROWS * (LD / 2); i++) count[rest[i] & 15]++, count[rest[i] >> 4]++;
    const long total = (long)ROWS * LD;
    unsigned freq[16], cum[17], top = 0;
    long given = 0;
    for (int k = 0; k < 16; k++) {
        freq[k] = count[k] ? std::max<long>(1, (long)((double)count[k] * RM / total + 0.5)) : 0;
        given += freq[k];
        if (count[k] > count[top]) top = k;
    }
    freq[top] = (unsigned)((long)freq[top] + (long)RM - given);  // the most common code takes up the rounding
    cum[0] = 0;
    for (int k = 0; k < 16; k++) cum[k + 1] = cum[k] + freq[k];
    memset(tab, 0, RTAB);
    for (int k = 0; k < 16; k++) ((uint16_t *)tab)[k] = (uint16_t)freq[k];
    const size_t start = out.size();
    uint8_t buf[256];
    for (int r = 0; r < ROWS; r++) {
        uint8_t *ptr = buf + sizeof buf;
        uint32_t x = RL;
        for (int j = LD - 1; j >= 0; j--) {
            const unsigned k = (rest[(size_t)r * (LD / 2) + (j >> 1)] >> ((j & 1) * 4)) & 15;
            const uint32_t most = ((RL >> RM_BITS) << 8) * freq[k];
            while (x >= most) *--ptr = (uint8_t)(x & 255), x >>= 8;
            x = ((x / freq[k]) << RM_BITS) + (x % freq[k]) + cum[k];
        }
        ptr -= 4;
        ptr[0] = (uint8_t)x, ptr[1] = (uint8_t)(x >> 8), ptr[2] = (uint8_t)(x >> 16), ptr[3] = (uint8_t)(x >> 24);
        lens[r] = (uint8_t)(buf + sizeof buf - ptr);
        out.insert(out.end(), ptr, buf + sizeof buf);
    }
    *(uint32_t *)(tab + 32) = (uint32_t)(out.size() - start);
}

struct Dev {  // an unpacked state
    void *block = nullptr;
    size_t bytes = 0;
    bool pooled = false;  // scored in passing: its block is the pool's
    F2State st;
    std::vector<int> spans;
};

struct Ticket {  // a packed state on its way to the device
    void *dev = nullptr;
    size_t bytes = 0;
    cudaEvent_t done = nullptr;  // its transfer's end; none when it was copied at once
    F2Head head;
    std::vector<int> spans;
};

struct Slab {
    void *host = nullptr;
    cudaEvent_t done = nullptr;  // the end of the last transfer out of it
    bool sent = false;
};

long f2_held(F2 *) { return HELD.load(); }

/* Staging is one thread's work at a time (sending), and the table of
   tickets is locked only to put one in or take one out, so that a pass's
   thread taking a state never waits for the copy of another */
long f2_stage(F2 *c, const void *blob, long bytes) {
    static std::mutex sending;
    std::lock_guard<std::mutex> one_sender(sending);
    auto stage = [&]() -> long {
        F2Head h;
        if (bytes < (long)sizeof h) return fail("a packed state shorter than its header", (int)bytes) - 1;
        memcpy(&h, blob, sizeof h);
        if (!sound(h) || (long)parts(h).end != bytes) return fail("a packed state whose header does not say its size", (int)bytes) - 1;
        if (!c->sent) {
            const char *n = getenv("SLABS"), *mb = getenv("SLAB_MB");
            c->nslabs = n ? atoi(n) : 12, c->slab_bytes = (size_t)((mb ? atof(mb) : 64) * 1048576);
            if (c->nslabs < 1) c->nslabs = 1;
            // a stream the default one does not wait for (and that does not wait for it): a plain one would take turns with the passes
            if (cudaStreamCreateWithFlags(&c->sent, cudaStreamNonBlocking) != cudaSuccess) return fail("no stream to send states on", 0) - 1;
            c->slabs = new Slab[c->nslabs];
        }
        Ticket *t = new Ticket();
        t->bytes = bytes, t->head = h;
        const Parts p = parts(h);
        t->spans.assign((const int *)((const char *)blob + p.span), (const int *)((const char *)blob + p.span) + (size_t)h.spans * 2);
        if (!(t->dev = palloc(bytes))) {
            {  // between two passes (this thread is not the passes'): what they left is given back
                std::lock_guard<std::mutex> lock(c->one);
                shed(c);
            }
            t->dev = palloc(bytes);
        }
        if (!t->dev) {
            delete t;
            fail("no room on the device for a packed state", (int)(bytes >> 20));
            return -2;
        }
        bool ok;
        if ((size_t)bytes <= c->slab_bytes) {
            // through a pinned slab, taken in turn, each only once its last transfer is done
            Slab &s = c->slabs[c->slab];
            c->slab = (c->slab + 1) % c->nslabs;
            if (!s.host) ok = cudaHostAlloc(&s.host, c->slab_bytes, cudaHostAllocDefault) == cudaSuccess && cudaEventCreate(&s.done) == cudaSuccess;
            else ok = !s.sent || cudaEventSynchronize(s.done) == cudaSuccess;
            if (ok) {
                memcpy(s.host, blob, bytes);
                ok = cudaEventCreate(&t->done) == cudaSuccess && cudaMemcpyAsync(t->dev, s.host, bytes, cudaMemcpyHostToDevice, c->sent) == cudaSuccess &&
                     cudaEventRecord(t->done, c->sent) == cudaSuccess && cudaEventRecord(s.done, c->sent) == cudaSuccess;
                s.sent = ok;
            }
        } else
            ok = cudaMemcpy(t->dev, blob, bytes, cudaMemcpyHostToDevice) == cudaSuccess;
        if (!ok) {
            if (t->done) cudaEventDestroy(t->done);
            pfree(t->dev, bytes);
            delete t;
            return fail("a packed state could not be sent", 0) - 1;
        }
        std::lock_guard<std::mutex> lock(c->staging);
        for (size_t i = 0; i < c->tickets.size(); i++)
            if (!c->tickets[i]) {
                c->tickets[i] = t;
                return (long)i + 1;
            }
        c->tickets.push_back(t);
        return (long)c->tickets.size();
    };
    return stage();
}

/* a ticket taken out of the table, its transfer waited for; none for a number that is no ticket */
static Ticket *arrived(F2 *c, long ticket) {
    Ticket *t;
    {
        std::lock_guard<std::mutex> lock(c->staging);
        if (ticket < 1 || ticket > (long)c->tickets.size() || !c->tickets[ticket - 1]) return nullptr;
        t = c->tickets[ticket - 1];
        c->tickets[ticket - 1] = nullptr;
    }
    if (t->done) {
        if (cudaEventSynchronize(t->done) != cudaSuccess) fail("a staged state's transfer", 0);
        cudaEventDestroy(t->done);
    }
    return t;
}

static bool unpack(F2 *c, const F2Packed *p);

/* a staged state unpacked into a block of its own */
static long take(F2 *c, long ticket, int keep) {
    c->mark = now();
    Ticket *t = arrived(c, ticket);
    if (!t) return fail("no such staged state", (int)ticket) - 1;
    lap(c, P_TWAIT);
    const F2Head &h = t->head;
    const bool int8 = keep || h.kind == 0;
    const Parts p = parts(h);
    const Lay l = lay(h, int8);
    Dev *d = new Dev();
    d->bytes = l.end, d->pooled = !keep, d->spans.swap(t->spans);
    auto fill = [&]() -> bool {
        if (h.kind == 1 && (!c->K || h.bytes != c->bytes || h.rank != c->rank)) return fail("a state coded by another book than the reader's", h.bytes);
        if (d->pooled) d->block = palloc(l.end);
        else dalloc_hard(&d->block, l.end);
        if (!d->block) return fail("no room on the device for a state", (int)(l.end >> 20));
        lap(c, P_TROOM);
        char *b = (char *)d->block;
        const char *s = (const char *)t->dev;
        if (h.kind == 1) {
            if (!angles(c, h.tokens)) return false;
            F2Packed u;
            memset(&u, 0, sizeof u);
            u.tokens = h.tokens, u.kept = int8, u.exact = h.exact;
            u.joint = s + p.joint, u.at = (const int *)(s + p.at), u.rows = s + p.rows, u.rms = s + p.rms;
            u.cos = (const float *)c->cosb.p, u.sin = (const float *)c->sinb.p;
            CU(cudaMemcpyAsync(b + l.low, s + p.left[0], p.rans - p.left[0], cudaMemcpyDeviceToDevice));  // before unpack's synchronize
            Rans ra;
            for (int i = 0; i < 9; i++) ra.lens[i] = (const uint8_t *)s + p.rlen[i], ra.tab[i] = (const uint8_t *)s + p.rtab[i], ra.out[i] = (uint8_t *)b + l.rest[i];
            ra.data = (const uint8_t *)s + p.rans;
            rans_k<<<9 * LH, LD>>>(ra);
            if (int8) u.k7 = b + l.k7, u.v7 = b + l.v7, u.k11 = b + l.k11, u.k7_scale = (float *)(b + l.k7s), u.v7_scale = (float *)(b + l.v7s), u.k11_scale = (float *)(b + l.k11s);
            else u.y = b + l.y;
            if (!unpack(c, &u)) return false;
        } else {
            // with no book a state is kept as the device holds it: its parts are copied
            const size_t T = h.tokens;
            const std::pair<size_t, std::pair<size_t, size_t>> same[] = {{l.k7, {p.k7, T * 512}}, {l.v7, {p.v7, T * 512}}, {l.k11, {p.k11, T * 512}},
                                                                         {l.k7s, {p.k7s, 512 * 4}}, {l.v7s, {p.v7s, 2 * T * 4}}, {l.k11s, {p.k11s, 512 * 4}}};
            for (auto &x : same) CU(cudaMemcpyAsync(b + x.first, s + x.second.first, x.second.second, cudaMemcpyDeviceToDevice));
            for (int i = 0; i < 9; i++) {
                CU(cudaMemcpyAsync(b + l.rec[i], s + p.rec[i], (size_t)LH * LD * LD * 2, cudaMemcpyDeviceToDevice));
                CU(cudaMemcpyAsync(b + l.conv[i], s + p.conv[i], (size_t)LQKV * h.conv * 2, cudaMemcpyDeviceToDevice));
            }
            CU(cudaStreamSynchronize(0));
        }
        F2State &st = d->st;
        memset(&st, 0, sizeof st);
        st.len = h.tokens, st.kind = int8 ? 0 : 1, st.conv_len = h.conv, st.spans = h.spans, st.span = d->spans.data();
        for (int gq = 0; gq < NG; gq++) {
            if (int8) {
                st.k7[gq] = b + l.k7 + gq * HD, st.v7[gq] = b + l.v7 + gq * HD, st.k11[gq] = b + l.k11 + gq * HD;
                st.k7_scale[gq] = (float *)(b + l.k7s) + gq * HD, st.v7_scale[gq] = (float *)(b + l.v7s) + (size_t)gq * h.tokens, st.k11_scale[gq] = (float *)(b + l.k11s) + gq * HD;
            } else
                st.k7[gq] = b + l.y + gq * HD * 2, st.v7[gq] = b + l.y + (512 + gq * HD) * 2, st.k11[gq] = b + l.y + (1024 + gq * HD) * 2;
        }
        st.k7_step = st.v7_step = st.k11_step = int8 ? 512 : 1536 * 2;
        st.rank = h.rank;
        for (int i = 0; i < 9; i++) {
            const int li = LINEAR[i];
            st.conv[li] = b + l.conv[i];
            if (h.kind == 1) st.left[li] = b + l.left[i], st.right[li] = b + l.right[i], st.rest[li] = b + l.rest[i], st.scale[li] = b + l.scale[i];
            else st.rec[li] = b + l.rec[i];
        }
        return true;
    };
    auto undo = [&]() {  // the block of a try that failed
        if (d->pooled) pfree(d->block, l.end);
        else dfree(d->block, d->block ? l.end : 0);
        d->block = nullptr;
    };
    const int failed = again(c, [&]() {
        undo();
        return fill();
    });
    pfree(t->dev, t->bytes);
    delete t;
    if (failed) {
        undo();
        delete d;
        return failed;
    }
    for (size_t i = 0; i < c->devs.size(); i++)
        if (!c->devs[i]) {
            c->devs[i] = d;
            return (long)i + 1;
        }
    c->devs.push_back(d);
    return (long)c->devs.size();
}

long f2_take(F2 *c, long ticket, int keep) {
    std::lock_guard<std::mutex> lock(c->one);
    return take(c, ticket, keep);
}

long f2_put(F2 *c, const void *blob, long bytes, int keep) {
    long t = f2_stage(c, blob, bytes);
    return t < 0 ? t : f2_take(c, t, keep);
}

void f2_unstage(F2 *c, long ticket) {
    Ticket *t = arrived(c, ticket);  // its transfer writes there until it is done
    if (!t) return;
    pfree(t->dev, t->bytes);
    delete t;
}

void f2_drop(F2 *c, long handle) {
    std::lock_guard<std::mutex> lock(c->one);
    if (handle < 1 || handle > (long)c->devs.size() || !c->devs[handle - 1]) return;
    Dev *d = c->devs[handle - 1];
    c->devs[handle - 1] = nullptr;
    if (d->pooled) pfree(d->block, d->bytes);
    else dfree(d->block, d->bytes);
    delete d;
}

int f2_tail(F2 *c, int B, const long *states, int N, const int *ids, const int *who, const int *at, int same, int K, const int *lens,
            float *out, int most) {
    std::lock_guard<std::mutex> lock(c->one);
    std::vector<F2State> st(B > 0 ? B : 0);
    for (int b = 0; b < B; b++) {
        if (states[b] < 1 || states[b] > (long)c->devs.size() || !c->devs[states[b] - 1]) return fail("no such state", (int)states[b]) - 1;
        st[b] = c->devs[states[b] - 1]->st;
    }
    return again(c, [&]() { return tail(c, B, st.data(), N, ids, who, at, same, K, lens, out, most); });
}

// ---------------------------------------------------------------- packing a new state

/* a token's row as the book codes it, a block a (token, tensor's head): the
   keys with their rotary position turned back out, each values head over
   its own root mean square (rms [2][T]). x [T][1536]; with xm, also the row
   less the book's mean */
__global__ void xrow_k(const bf16 *k7, const bf16 *v7, const bf16 *k11, const float *cs, const float *sn, const float *mean, float *x,
                       float *xm, float *rms, int T) {
    __shared__ float sh[8];
    __shared__ float val[HD];
    size_t t = blockIdx.x / 6;
    int blk = blockIdx.x % 6, gq = blk & 1, c = threadIdx.x;
    const bf16 *src = (blk < 2 ? k7 : blk < 4 ? v7 : k11) + (t * NG + gq) * HD;
    float a = bf2f(src[c]), out;
    if (blk == 2 || blk == 3) {
        float r = sqrtf(bsum(a * a, sh) * (1.f / HD));
        r = fmaxf(r, 1e-8f);
        if (c == 0) rms[(size_t)gq * T + t] = r;
        out = a / r;
    } else {
        val[c] = a;
        __syncthreads();
        out = a;
        if (c < 64) {  // turned back: by minus the angle
            const float co = cs[t * 64 + c], si = sn[t * 64 + c];
            out = c < 32 ? __fadd_rn(__fmul_rn(a, co), __fmul_rn(val[c + 32], si)) : __fadd_rn(__fmul_rn(a, co), __fmul_rn(-val[c - 32], si));
        }
    }
    size_t at = t * 1536 + blk * HD + c;
    x[at] = out;
    if (xm) xm[at] = out - mean[blk * HD + c];
}

/* a token's coefficients (C [T][K], the row less the mean times the book's
   transform) to their bins and the squared error the bins leave, a block a
   token: a bin is the coefficient over its step, floored, within its width */
__global__ void bins_k(const float *C, const float *step, const float *halfw, int K, uint8_t *bins, float *err) {
    __shared__ float sh[8];
    size_t t = blockIdx.x;
    float e = 0;
    for (int k = threadIdx.x; k < K; k += blockDim.x) {
        float cq = C[t * K + k] / step[k], q = fminf(fmaxf(floorf(cq), -halfw[k]), halfw[k] - 1), d = (q + 0.5f - cq) * step[k];
        e += d * d;
        bins[t * K + k] = (uint8_t)(q + halfw[k]);
    }
    e = bsum(e, sh);
    if (threadIdx.x == 0) err[t] = e;
}

/* a token's bins packed end to end into its bytes, a thread a byte: the bits of every bin that reaches into it */
__global__ void bits_k(const uint8_t *bins, const int *firstbit, const int *bytefirst, int K, int bytes, uint8_t *out, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t t = i / bytes;
    int b = i % bytes, lo = b * 8;
    unsigned v = 0;
    for (int k = bytefirst[b]; k < K && firstbit[k] < lo + 8; k++) {
        int rel = firstbit[k] - lo;
        unsigned q = bins[t * K + k];
        v |= rel >= 0 ? q << rel : q >> -rel;
    }
    out[i] = (uint8_t)v;
}

/* rows picked out in half precision: the tokens kept exact. A thread a number */
__global__ void pick_k(const float *x, const int *at, __half *out, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    out[i] = __float2half(x[(size_t)at[i / 1536] * 1536 + i % 1536]);
}

/* floats to halves, a thread a number */
__global__ void half_k(const float *x, __half *out, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = __float2half(x[i]);
}

/* recurrent states as a state keeps them, bf16, widened again: what their coding starts from */
__global__ void bfround_k(const float *x, float *out, bf16 *kept, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    bf16 b = f2bf(x[i]);
    if (kept) kept[i] = b;
    if (out) out[i] = bf2f(b);
}

/* what a low-rank product leaves of a matrix, four bits an entry over a
   scale a row, a block a (matrix, row): the rest is the matrix less left
   times right (int8 and the pairs' scales, as they are kept), its scale the row's largest
   magnitude over 7, an entry its rest over the scale, rounded, within -7..7,
   plus 7; two entries a byte, the low half first */
__global__ void rest_k(const float *a, const int8_t *left, const int8_t *right, const float *fs, int rank, uint8_t *rest, __half *scale) {
    __shared__ float sh[4];
    __shared__ float r[LD];
    size_t m = blockIdx.x / LD;
    int i = blockIdx.x % LD, j = threadIdx.x;
    float x = 0;
    for (int k = 0; k < rank; k++) x += (float)(left[(m * LD + i) * rank + k] * right[(m * rank + k) * LD + j]) * fs[m * rank + k];
    x = a[(m * LD + i) * LD + j] - x;
    float most = bmax(fabsf(x), sh);
    __half sc = __float2half(fmaxf(most, 1e-12f) / 7.f);
    float s = __half2float(sc);
    r[j] = s > 0 ? fminf(fmaxf(rintf(x / s), -7.f), 7.f) + 7.f : 7.f;
    __syncthreads();
    if (j == 0) scale[m * LD + i] = sc;
    if (!(j & 1)) rest[(m * LD + i) * (LD / 2) + j / 2] = (uint8_t)((int)r[j] | ((int)r[j + 1] << 4));
}

/* keys or values as int8 with no book (model.int8 as it was): a scale a
   channel over the tokens (keys) or a token over the channels (values), the
   largest magnitude times one 127th (as PyTorch divides by a constant, which
   states kept by a reader on it have in them), and each number over its
   scale, rounded */
__global__ void plain_kscale_k(const bf16 *x, int T, float *scales) {
    __shared__ float sh[8];
    int col = blockIdx.x;  // [2][256]
    float m = 0;
    for (int t = threadIdx.x; t < T; t += blockDim.x) m = fmaxf(m, fabsf(bf2f(x[(size_t)t * 512 + col])));
    m = bmax(m, sh);
    if (threadIdx.x == 0) scales[col] = fmaxf(m, 1e-8f) * (1.f / 127.f);
}

__global__ void plain_vscale_k(const bf16 *x, int T, float *scales) {
    __shared__ float sh[8];
    size_t t = blockIdx.x >> 1;
    int gq = blockIdx.x & 1;
    float m = bmax(fabsf(bf2f(x[(t * NG + gq) * HD + threadIdx.x])), sh);
    if (threadIdx.x == 0) scales[(size_t)gq * T + t] = fmaxf(m, 1e-8f) * (1.f / 127.f);
}

__global__ void plain_int8_k(const bf16 *x, int T, const float *scales, int by_token, int8_t *out, size_t n) {
    size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    size_t t = i / 512;
    int col = i % 512;
    out[i] = (int8_t)rintf(bf2f(x[i]) / (by_token ? scales[(size_t)(col >> 8) * T + t] : scales[col]));
}

/* columns made orthonormal, in place: a [n][p] (rows of p), by Gram-Schmidt twice over */
static void orth(float *a, int n, int p) {
    for (int j = 0; j < p; j++) {
        for (int pass = 0; pass < 2; pass++)
            for (int k = 0; k < j; k++) {
                double d = 0;
                for (int i = 0; i < n; i++) d += (double)a[i * p + k] * a[i * p + j];
                for (int i = 0; i < n; i++) a[i * p + j] -= (float)d * a[i * p + k];
            }
        double nn = 0;
        for (int i = 0; i < n; i++) nn += (double)a[i * p + j] * a[i * p + j];
        float inv = nn > 1e-30 ? (float)(1.0 / sqrt(nn)) : 0.f;
        for (int i = 0; i < n; i++) a[i * p + j] *= inv;
    }
}

/* a symmetric matrix's eigenvalues and eigenvectors by Jacobi rotations: m [p][p] is spent, v [p][p] takes the vectors as columns */
static void eigen(double *m, double *v, int p) {
    for (int i = 0; i < p * p; i++) v[i] = i % (p + 1) == 0;
    for (int sweep = 0; sweep < 30; sweep++) {
        double off = 0;
        for (int i = 0; i < p; i++)
            for (int j = i + 1; j < p; j++) off += m[i * p + j] * m[i * p + j];
        if (off < 1e-28) break;
        for (int a = 0; a < p; a++)
            for (int b = a + 1; b < p; b++) {
                if (fabs(m[a * p + b]) < 1e-300) continue;
                double th = (m[b * p + b] - m[a * p + a]) / (2 * m[a * p + b]);
                double t = (th >= 0 ? 1 : -1) / (fabs(th) + sqrt(th * th + 1)), cs = 1 / sqrt(t * t + 1), sn = t * cs;
                for (int k = 0; k < p; k++) {
                    double x = m[k * p + a], y = m[k * p + b];
                    m[k * p + a] = cs * x - sn * y, m[k * p + b] = sn * x + cs * y;
                }
                for (int k = 0; k < p; k++) {
                    double x = m[a * p + k], y = m[b * p + k];
                    m[a * p + k] = cs * x - sn * y, m[b * p + k] = sn * x + cs * y;
                }
                for (int k = 0; k < p; k++) {
                    double x = v[k * p + a], y = v[k * p + b];
                    v[k * p + a] = cs * x - sn * y, v[k * p + b] = sn * x + cs * y;
                }
            }
    }
}

/* The recurrent states of the nine layers (A: 144 matrices [128][128] on the
   device, as a state keeps them) each as its first rank singular triples
   and the rest in four bits (joint.low): the leading subspace by three
   rounds of subspace iteration from the book's fixed directions, the
   products on the device, the small orthogonalisations and one small
   decomposition a matrix on the host. Each singular pair's vectors are kept
   as int8 over their largest magnitudes, the product of the two scales
   beside them, and the rest is taken against the product as kept. left
   [144][128][rank] and right [144][rank][128] (int8), fs [144][rank]
   (fp32), rest [144][128][64], scale [144][128] to the host */
static bool lowrank(F2 *c, Held &m, const float *A, int8_t *left, int8_t *right, float *fs, uint8_t *rest, uint16_t *scale) {
    const int M = 9 * LH, P = c->rank + 8, R = c->rank;
    const float one = 1, zero = 0;
    float *Y = (float *)m.get((size_t)M * LD * P * 4), *Z = (float *)m.get((size_t)M * LD * P * 4), *Bd = (float *)m.get((size_t)M * P * LD * 4);
    int8_t *dl = (int8_t *)m.get((size_t)M * LD * R), *dr = (int8_t *)m.get((size_t)M * R * LD);
    float *dfs = (float *)m.get((size_t)M * R * 4);
    __half *ds = (__half *)m.get((size_t)M * LD * 2);
    uint8_t *drest = (uint8_t *)m.get((size_t)M * LD * (LD / 2));
    if (!Y || !Z || !Bd || !dl || !dr || !dfs || !ds || !drest) return fail("out of memory for a state's packing", 0);
    std::vector<float> y((size_t)M * LD * P), b((size_t)M * P * LD);
    // a matrix is rows here and columns to cuBLAS, so each is its own transpose there: for A times a [128][P] block,
    // the block (as [P][128] there) times A as it lies; for A transposed times it, times A transposed there
    BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, P, LD, LD, &one, c->probe, P, 0, A, LD, LD * LD, &zero, Y, P, LD * P, M));
    for (int round = 0; round < 4; round++) {
        CU(cudaMemcpy(y.data(), Y, y.size() * 4, cudaMemcpyDeviceToHost));
        for (int i = 0; i < M; i++) orth(&y[(size_t)i * LD * P], LD, P);
        CU(cudaMemcpy(Y, y.data(), y.size() * 4, cudaMemcpyHostToDevice));
        if (round == 3) break;
        BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_N, CUBLAS_OP_T, P, LD, LD, &one, Y, P, LD * P, A, LD, LD * LD, &zero, Z, P, LD * P, M));  // A^T Q
        BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_N, CUBLAS_OP_N, P, LD, LD, &one, Z, P, LD * P, A, LD, LD * LD, &zero, Y, P, LD * P, M));  // A (A^T Q)
    }
    // B = Q^T A, [P][128] a matrix
    BL(cublasSgemmStridedBatched(c->cb, CUBLAS_OP_N, CUBLAS_OP_T, LD, P, LD, &one, A, LD, LD * LD, Y, P, LD * P, &zero, Bd, LD, P * LD, M));
    CU(cudaMemcpy(b.data(), Bd, b.size() * 4, cudaMemcpyDeviceToHost));
    std::vector<double> g(P * P), v(P * P);
    std::vector<int> ord(P);
    std::vector<double> lv(LD), rv(LD);
    for (int i = 0; i < M; i++) {
        const float *q = &y[(size_t)i * LD * P], *bb = &b[(size_t)i * P * LD];
        for (int r = 0; r < P; r++)
            for (int s = r; s < P; s++) {
                double d = 0;
                for (int j = 0; j < LD; j++) d += (double)bb[r * LD + j] * bb[s * LD + j];
                g[r * P + s] = g[s * P + r] = d;
            }
        eigen(g.data(), v.data(), P);
        for (int r = 0; r < P; r++) ord[r] = r;
        std::sort(ord.begin(), ord.end(), [&](int a, int bq) { return g[a * P + a] > g[bq * P + bq]; });
        for (int r = 0; r < R; r++) {
            const int e = ord[r];
            const double sv = sqrt(g[e * P + e] > 0 ? g[e * P + e] : 0);
            double lm = 0, rm = 0;
            for (int row = 0; row < LD; row++) {  // left: Q times the vector, times the singular value
                double d = 0;
                for (int k = 0; k < P; k++) d += (double)q[row * P + k] * v[k * P + e];
                lv[row] = d * sv, lm = std::max(lm, fabs(lv[row]));
            }
            for (int j = 0; j < LD; j++) {  // right: the vector's row of B over the singular value
                double d = 0;
                for (int k = 0; k < P; k++) d += v[k * P + e] * bb[k * LD + j];
                rv[j] = sv > 1e-30 ? d / sv : 0, rm = std::max(rm, fabs(rv[j]));
            }
            // each vector over its largest magnitude, in 127 steps a side; the pair's scale is the product of the two
            const double ls = lm > 0 ? lm / 127 : 1, rs = rm > 0 ? rm / 127 : 1;
            for (int row = 0; row < LD; row++) left[((size_t)i * LD + row) * R + r] = (int8_t)std::lrint(lv[row] / ls);
            for (int j = 0; j < LD; j++) right[((size_t)i * R + r) * LD + j] = (int8_t)std::lrint(rv[j] / rs);
            fs[(size_t)i * R + r] = (float)(ls * rs);
        }
    }
    CU(cudaMemcpy(dl, left, (size_t)M * LD * R, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(dr, right, (size_t)M * R * LD, cudaMemcpyHostToDevice));
    CU(cudaMemcpy(dfs, fs, (size_t)M * R * 4, cudaMemcpyHostToDevice));
    rest_k<<<M * LD, LD>>>(A, dl, dr, dfs, R, drest, ds);
    CU(cudaMemcpy(rest, drest, (size_t)M * LD * (LD / 2), cudaMemcpyDeviceToHost));
    CU(cudaMemcpy(scale, ds, (size_t)M * LD * 2, cudaMemcpyDeviceToHost));
    return true;
}

static bool prefill(F2 *c, const F2Fill *f);

static long read(F2 *c, int T, const int *ids, int spans, const int *span, const char *tail, int tail_bytes, int null, void *blob, long room) {
    Held m;
    bf16 *k7 = (bf16 *)m.get((size_t)T * 512 * 2), *v7 = (bf16 *)m.get((size_t)T * 512 * 2), *k11 = (bf16 *)m.get((size_t)T * 512 * 2),
         *conv = (bf16 *)m.get((size_t)9 * LQKV * CW * 2);
    float *rec = (float *)m.get((size_t)9 * LH * LD * LD * 4);
    if (!k7 || !v7 || !k11 || !conv || !rec) return fail("out of memory for a prefill", T) - 1;
    F2Fill f;
    memset(&f, 0, sizeof f);
    f.tokens = T, f.ids = ids, f.k7 = k7, f.v7 = v7, f.k11 = k11;
    for (int i = 0; i < 9; i++) f.conv[LINEAR[i]] = conv + (size_t)i * LQKV * CW, f.rec[LINEAR[i]] = rec + (size_t)i * LH * LD * LD;
    if (!prefill(c, &f)) return -1;
    c->mark = now();
    F2Head h;
    memset(&h, 0, sizeof h);
    memcpy(h.magic, "F2STATE3", 8);
    h.kind = c->K ? 1 : 0, h.tokens = T, h.spans = spans, h.bytes = c->K ? c->bytes : 0, h.rank = c->K ? c->rank : 0, h.conv = CW, h.tail = tail_bytes, h.null = null;
    char *out = (char *)blob;
    auto pack = [&]() -> bool {
        const size_t n = (size_t)T * 1536, M = 9 * LH;
        if (h.kind == 1) {
            const int K = c->K;
            if (!angles(c, T)) return false;
            float *x = (float *)m.get(n * 4), *xm = (float *)m.get(n * 4), *rms = (float *)m.get((size_t)2 * T * 4), *C = (float *)m.get((size_t)T * K * 4),
                  *err = (float *)m.get((size_t)T * 4), *A = (float *)m.get(M * LD * LD * 4);
            uint8_t *bins = (uint8_t *)m.get((size_t)T * K), *pk = (uint8_t *)m.get((size_t)T * c->bytes);
            __half *rmsh = (__half *)m.get((size_t)2 * T * 2);
            if (!x || !xm || !rms || !C || !err || !A || !bins || !pk || !rmsh) return fail("out of memory for a state's packing", T);
            const float one = 1, zero = 0;
            xrow_k<<<(size_t)T * 6, HD>>>(k7, v7, k11, (const float *)c->cosb.p, (const float *)c->sinb.p, c->mean32, x, xm, rms, T);
            // coefficients [T][K] = rows less the mean [T][1536] times the transform [K][1536] transposed
            BL(cublasSgemm(c->cb, CUBLAS_OP_T, CUBLAS_OP_N, K, T, 1536, &one, c->fwd, 1536, xm, 1536, &zero, C, K));
            bins_k<<<T, 256>>>(C, c->step, c->halfw, K, bins, err);
            bits_k<<<((size_t)T * c->bytes + 255) / 256, 256>>>(bins, c->firstbit, c->bytefirst, K, c->bytes, pk, (size_t)T * c->bytes);
            half_k<<<((size_t)2 * T + 255) / 256, 256>>>(rms, rmsh, (size_t)2 * T);
            bfround_k<<<(M * LD * LD + 255) / 256, 256>>>(rec, A, nullptr, M * LD * LD);
            // the tokens kept exact: those whose coding error is far over the median token's
            std::vector<float> e(T);
            CU(cudaMemcpy(e.data(), err, (size_t)T * 4, cudaMemcpyDeviceToHost));
            std::vector<float> sorted(e);
            std::nth_element(sorted.begin(), sorted.begin() + (T - 1) / 2, sorted.end());
            const float cutoff = c->exact * sorted[(T - 1) / 2];
            std::vector<int> at;
            for (int t = 0; t < T; t++)
                if (e[t] > cutoff) at.push_back(t);
            h.exact = (int)at.size();
            // the recurrent states first: the rests' codes say how long the state is
            std::vector<int8_t> left(M * LD * c->rank), right(M * c->rank * LD);
            std::vector<float> fs(M * c->rank);
            std::vector<uint16_t> scale(M * LD);
            std::vector<uint8_t> rest(M * LD * (LD / 2)), tabs(9 * RTAB), lens(9 * ROWS), codes;
            if (!lowrank(c, m, A, left.data(), right.data(), fs.data(), rest.data(), scale.data())) return false;
            for (int i = 0; i < 9; i++) rans_code(&rest[(size_t)i * ROWS * (LD / 2)], &tabs[i * RTAB], &lens[i * ROWS], codes);
            h.rans = (int)codes.size();
            const Parts p = parts(h);
            if ((long)p.end > room) return fail("no room for the packed state", (int)(p.end >> 20));
            memset(out, 0, p.end);
            if (h.exact) {
                int *dat = (int *)m.get(at.size() * 4);
                __half *rows = (__half *)m.get(at.size() * 1536 * 2);
                if (!dat || !rows) return fail("out of memory for a state's packing", h.exact);
                CU(cudaMemcpy(dat, at.data(), at.size() * 4, cudaMemcpyHostToDevice));
                pick_k<<<(at.size() * 1536 + 255) / 256, 256>>>(x, dat, rows, at.size() * 1536);
                CU(cudaMemcpy(out + p.rows, rows, at.size() * 1536 * 2, cudaMemcpyDeviceToHost));
                memcpy(out + p.at, at.data(), at.size() * 4);
            }
            CU(cudaMemcpy(out + p.joint, pk, (size_t)T * c->bytes, cudaMemcpyDeviceToHost));
            CU(cudaMemcpy(out + p.rms, rmsh, (size_t)2 * T * 2, cudaMemcpyDeviceToHost));
            for (int i = 0; i < 9; i++) {
                const size_t a = (size_t)i * LH;
                memcpy(out + p.left[i], &left[a * LD * c->rank], (size_t)LH * LD * c->rank);
                memcpy(out + p.right[i], &right[a * c->rank * LD], (size_t)LH * c->rank * LD);
                memcpy(out + p.right[i] + (size_t)LH * c->rank * LD, &fs[a * c->rank], (size_t)LH * c->rank * 4);
                memcpy(out + p.scale[i], &scale[a * LD], (size_t)LH * LD * 2);
                CU(cudaMemcpy(out + p.conv[i], conv + (size_t)i * LQKV * CW, (size_t)LQKV * CW * 2, cudaMemcpyDeviceToHost));
                memcpy(out + p.rlen[i], &lens[(size_t)i * ROWS], ROWS);
                memcpy(out + p.rtab[i], &tabs[(size_t)i * RTAB], RTAB);
            }
            memcpy(out + p.rans, codes.data(), codes.size());
            memcpy(out + p.ids, ids, (size_t)T * 4);
            memcpy(out + p.span, span, (size_t)spans * 8);
            memcpy(out + p.tail, tail, tail_bytes);
            return true;
        }
        const Parts p = parts(h);
        if ((long)p.end > room) return fail("no room for the packed state", (int)(p.end >> 20));
        memset(out, 0, p.end);
        int8_t *q = (int8_t *)m.get((size_t)T * 512);
        float *ks = (float *)m.get(512 * 4), *vs = (float *)m.get((size_t)2 * T * 4);
        bf16 *rb = (bf16 *)m.get(M * LD * LD * 2);
        if (!q || !ks || !vs || !rb) return fail("out of memory for a state's packing", T);
        const std::pair<const bf16 *, std::pair<size_t, size_t>> three[] = {{k7, {p.k7, p.k7s}}, {v7, {p.v7, p.v7s}}, {k11, {p.k11, p.k11s}}};
        for (int i = 0; i < 3; i++) {
            const bool values = i == 1;
            if (values) plain_vscale_k<<<(size_t)T * 2, HD>>>(three[i].first, T, vs);
            else plain_kscale_k<<<512, 256>>>(three[i].first, T, ks);
            plain_int8_k<<<((size_t)T * 512 + 255) / 256, 256>>>(three[i].first, T, values ? vs : ks, values, q, (size_t)T * 512);
            CU(cudaMemcpy(out + three[i].second.first, q, (size_t)T * 512, cudaMemcpyDeviceToHost));
            CU(cudaMemcpy(out + three[i].second.second, values ? vs : ks, values ? (size_t)2 * T * 4 : 512 * 4, cudaMemcpyDeviceToHost));
        }
        bfround_k<<<(M * LD * LD + 255) / 256, 256>>>(rec, nullptr, rb, M * LD * LD);
        for (int i = 0; i < 9; i++) {
            CU(cudaMemcpy(out + p.rec[i], rb + (size_t)i * LH * LD * LD, (size_t)LH * LD * LD * 2, cudaMemcpyDeviceToHost));
            CU(cudaMemcpy(out + p.conv[i], conv + (size_t)i * LQKV * CW, (size_t)LQKV * CW * 2, cudaMemcpyDeviceToHost));
        }
        memcpy(out + p.ids, ids, (size_t)T * 4);
        memcpy(out + p.span, span, (size_t)spans * 8);
        memcpy(out + p.tail, tail, tail_bytes);
        return true;
    };
    if (!pack()) return -1;
    memcpy(out, &h, sizeof h);
    CU(cudaGetLastError());
    lap(c, P_FPACK);
    return (long)parts(h).end;
}

long f2_read(F2 *c, int T, const int *ids, int spans, const int *span, const char *tail, int tail_bytes, int null, void *blob, long room) {
    std::lock_guard<std::mutex> lock(c->one);
    long bytes = -1;
    const int failed = again(c, [&]() { return (bytes = read(c, T, ids, spans, span, tail, tail_bytes, null, blob, room)) >= 0; });
    return failed ? failed : bytes;
}

int f2_raw(F2 *c, int T, const int *ids, void *k7, void *v7, void *k11) {
    std::lock_guard<std::mutex> lock(c->one);
    auto raw = [&]() -> bool {
        Held m;
        bf16 *d7 = (bf16 *)m.get((size_t)T * 512 * 2), *dv = (bf16 *)m.get((size_t)T * 512 * 2), *d11 = (bf16 *)m.get((size_t)T * 512 * 2),
             *conv = (bf16 *)m.get((size_t)9 * LQKV * CW * 2);
        float *rec = (float *)m.get((size_t)9 * LH * LD * LD * 4);
        if (!d7 || !dv || !d11 || !conv || !rec) return fail("out of memory for a prefill", T);
        F2Fill f;
        memset(&f, 0, sizeof f);
        f.tokens = T, f.ids = ids, f.k7 = d7, f.v7 = dv, f.k11 = d11;
        for (int i = 0; i < 9; i++) f.conv[LINEAR[i]] = conv + (size_t)i * LQKV * CW, f.rec[LINEAR[i]] = rec + (size_t)i * LH * LD * LD;
        if (!prefill(c, &f)) return false;
        CU(cudaMemcpy(k7, d7, (size_t)T * 512 * 2, cudaMemcpyDeviceToHost));
        CU(cudaMemcpy(v7, dv, (size_t)T * 512 * 2, cudaMemcpyDeviceToHost));
        CU(cudaMemcpy(k11, d11, (size_t)T * 512 * 2, cudaMemcpyDeviceToHost));
        return true;
    };
    return again(c, raw);
}

// ---------------------------------------------------------------- a run's paragraphs: their scores, and their order

void f2_less(int n, const float *row, const float *null, const float *root, float *out) {
    for (int i = 0; i < n; i++) {
        const float less = row[i] - null[i];
        out[i] = less / root[i];
    }
}

void f2_fuse(int n, const double *bm, const float *att, const int *of, double weight, double neighbour, double shard, int *order) {
    std::vector<double> fused(n), near(n);
    auto z = [&](auto get, double scale) {  // over the run's mean and deviation
        double mean = 0, dev = 0;
        for (int i = 0; i < n; i++) mean += get(i);
        mean /= n > 1 ? n : 1;
        for (int i = 0; i < n; i++) dev += (get(i) - mean) * (get(i) - mean);
        dev = n > 1 ? sqrt(dev / (n - 1)) : 0;
        for (int i = 0; i < n; i++) fused[i] += scale * (get(i) - mean) / (dev + 1e-9);
    };
    z([&](int i) { return bm[i]; }, 1.0);
    z([&](int i) { return (double)att[i]; }, weight);
    for (int i = 0; i < n; i++) {  // the better of its two neighbours in the same shard
        double best = -INFINITY;
        if (i > 0 && of[i - 1] == of[i]) best = fused[i - 1];
        if (i + 1 < n && of[i + 1] == of[i] && fused[i + 1] > best) best = fused[i + 1];
        near[i] = best > -INFINITY ? fused[i] + neighbour * best : fused[i];
    }
    for (int i = 0; i < n;) {  // the best of its shard
        int j = i;
        double best = -INFINITY;
        for (; j < n && of[j] == of[i]; j++) best = near[j] > best ? near[j] : best;
        for (; i < j; i++) fused[i] = near[i] + shard * best;
    }
    for (int i = 0; i < n; i++) order[i] = i;
    std::stable_sort(order, order + n, [&](int a, int b) { return fused[a] > fused[b]; });
}
