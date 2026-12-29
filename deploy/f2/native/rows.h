/* Kernels of f2pass.cu written for the processor, a row at a time and its
   numbers eight at once, where a block's threads are the numbers of a row.
   processor.py puts the function given here in the place of the launch of
   the kernel of its name: it takes the launch's grid and the kernel's
   arguments and leaves in memory what the kernel does, but for the order of
   its sums and the last bit of an exponential. Reading a shard for the first
   time ran longer in these than in its products. A kernel that has none is
   launched as f2pass.cu has it. */
#include <vector>

// the C library's exponential of eight numbers at once, for a loop that asks for one at a time
#pragma omp declare simd notinbranch
extern "C" float expf(float) noexcept;

static void widen(const bf16 *p, bool half, int n, float *to) { get((const char *)p, half ? CUDA_R_16F : CUDA_R_16BF, n, to); }
static void narrow(const float *v, bool half, int n, bf16 *to) { put(v, n, half ? CUDA_R_16F : CUDA_R_16BF, (char *)to); }
static float squares(const float *v, int n) {
    float s = 0;
#pragma omp simd reduction(+ : s)
    for (int i = 0; i < n; i++) s += v[i] * v[i];
    return s;
}

static void norm_k(dim3 grid, bf16 *h, const bf16 *add, const bf16 *emb, int N, const float *w1, bf16 *x, bool H) {
#pragma omp parallel for
    for (long r = 0; r < (long)grid.x; r++) {
        float v[HID], a[HID];
        widen(emb ? emb + r % N * HID : h + r * HID, false, HID, v);
        if (add) {
            widen(add + r * HID, H, HID, a);
            for (int i = 0; i < HID; i++) v[i] = rbf(v[i] + a[i]);
        }
        if (emb || add) narrow(v, false, HID, h + r * HID);
        if (!x) continue;
        const float rs = rsqrtf(squares(v, HID) * (1.f / HID) + EPS);
        for (int i = 0; i < HID; i++) v[i] = v[i] * rs * w1[i];
        narrow(v, H, HID, x + r * HID);
    }
}

static void conv_k(dim3 grid, const bf16 *lin, int each, const bf16 *const *conv, int clen, const bf16 *w, const int *src, int N,
                   const float *negA, const float *dtb, __half *X, float *qf, float *kf, float *v, float *beta, float *g, int NP, bool H) {
    std::vector<float> by((size_t)KS * LQKV);  // the factors of the kernel's first input, then of its second, ...
    for (int c = 0; c < LQKV; c++)
        for (int j = 0; j < KS; j++) by[j * LQKV + c] = bf2f(w[c * KS + j]);
#pragma omp parallel for
    for (long r = 0; r < (long)grid.x / LH; r++) {
        const size_t b = r / N, n = r % N, lb = each ? b * N : 0;
        float in[LQKV], a[LQKV] = {}, gates[2 * LH];
        for (int j = 0; j < KS; j++) {
            const int s = src[n * KS + j] - (KS - 1);
            const float *f = &by[(size_t)j * LQKV];
            if (s >= 0) widen(lin + (lb + s) * LIN, H, LQKV, in);
            else
                for (int c = 0; c < LQKV; c++) in[c] = bf2f(conv[b][(size_t)c * clen + clen + s]);
            for (int c = 0; c < LQKV; c++) a[c] += in[c] * f[c];
        }
#pragma omp simd
        for (int c = 0; c < LQKV; c++) a[c] = rbf(rbf(a[c]) * sigm(rbf(a[c])));
        widen(lin + (lb + n) * LIN + LQKV + LH * LD, H, 2 * LH, gates);
        for (int hd = 0; hd < LH; hd++) {
            float *q = a + hd * LD, *k = q + LH * LD;
            const float qs = rsqrtf(squares(q, LD) + EPS), ks = rsqrtf(squares(k, LD) + EPS);
            for (int i = 0; i < LD; i++) q[i] = q[i] * qs * 0.08838834764831845f, k[i] *= ks;
            const size_t bh = b * LH + hd, at = bh * NP + n;
            put(q, LD, X ? CUDA_R_16F : CUDA_R_32F, X ? (char *)(X + (bh * 2 * N + N + n) * LD) : (char *)(qf + at * LD));
            put(k, LD, X ? CUDA_R_16F : CUDA_R_32F, X ? (char *)(X + (bh * 2 * N + n) * LD) : (char *)(kf + at * LD));
            memcpy(v + at * LD, k + LH * LD, LD * 4);
            const float z = gates[LH + hd] + dtb[hd];
            beta[at] = rbf(sigm(gates[hd]));
            g[at] = negA[hd] * (z > 20.f ? z : log1pf(expf(z)));
        }
    }
}

static void pgate_k(dim3 grid, const float *say, int TP, const bf16 *lin, const float *w, bf16 *y) {
#pragma omp parallel for
    for (long i = 0; i < (long)grid.x; i++) {
        const size_t r = i / LH, hd = i % LH;
        const float *o = say + (hd * TP + r + (r / CH + hd * TP / CH + 1) * CH) * LD, rs = rsqrtf(squares(o, LD) * (1.f / LD) + EPS);
        float z[LD];
        widen(lin + r * LIN + LQKV + hd * LD, false, LD, z);
#pragma omp simd
        for (int j = 0; j < LD; j++) z[j] = rbf(w[j] * rbf(o[j] * rs)) * (z[j] * sigm(z[j]));
        narrow(z, false, LD, y + i * LD);
    }
}

static void swiglu_k(dim3, const bf16 *gu, bf16 *act, size_t n, bool H) {
#pragma omp parallel for
    for (long r = 0; r < (long)(n / MLP); r++) {
        float gt[MLP], up[MLP];
        widen(gu + r * 2 * MLP, H, MLP, gt), widen(gu + r * 2 * MLP + MLP, H, MLP, up);
#pragma omp simd
        for (int c = 0; c < MLP; c++) gt[c] = rbf(gt[c] * sigm(gt[c])) * up[c];
        narrow(gt, H, MLP, act + r * MLP);
    }
}

static void causal_k(dim3 grid, bf16 *Lb, int keys, int r0, int rows) {
#pragma omp parallel for
    for (long i = 0; i < (long)grid.x; i++) {
        bf16 *lb = Lb + i * keys;
        const int own = r0 + i % rows + 1;
        std::vector<float> p(own);
        float m = -INFINITY, sum = 0, *q = p.data();
        widen(lb, false, own, q);
#pragma omp simd reduction(max : m)
        for (int t = 0; t < own; t++) m = std::max(m, q[t]);
#pragma omp simd reduction(+ : sum)
        for (int t = 0; t < own; t++) sum += q[t] = expf(q[t] - m);
        const float inv = 1.f / sum;
        for (int t = 0; t < own; t++) q[t] *= inv;
        narrow(q, false, own, lb);
        memset(lb + own, 0, (size_t)(keys - own) * 2);
    }
}

static void psolve_k(dim3 grid, const float *U, const float *k, float *v, const float *beta, const float *cum, float *kq) {
#pragma omp parallel for
    for (long hc = 0; hc < (long)grid.x; hc++) {
        float *a = v + hc * CH * LD, *b = kq + 2 * hc * CH * LD;
        for (int t = 0; t < CH; t++) {
            const float *u = U + (hc * CH + t) * CH, *kt = k + (hc * CH + t) * LD, be = beta[hc * CH + t], ke = be * expf(cum[hc * CH + t]);
            float *x = a + t * LD, *y = b + t * LD;
            for (int j = 0; j < LD; j++) x[j] *= be, y[j] = kt[j] * ke;
            for (int s = 0; s < t; s++)
#pragma omp simd
                for (int j = 0; j < LD; j++) x[j] -= u[s] * a[s * LD + j], y[j] -= u[s] * b[s * LD + j];
        }
    }
}
