/* Exact multi-prime sparse Fock-vector kernels for the FIXED52 native convention (see ops_c.py).
   Masks: uint32 (< 2^24). Values: uint32 residues, layout val[(2*j + c) * n + idx] for prime j, c = 0 (Re) / 1 (Im).
   All primes < 2^31: sums of two residues < 2^32 fit uint64 trivially; products < 2^62. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
static void radix_sort(uint32_t *key, uint32_t *idx, uint32_t *tk, uint32_t *ti, int64_t n) {
    for (int pass = 0; pass < 3; pass++) {
        int sh = 8 * pass; int64_t cnt[257]; memset(cnt, 0, sizeof cnt);
        for (int64_t t = 0; t < n; t++) cnt[((key[t] >> sh) & 255) + 1]++;
        for (int b = 0; b < 256; b++) cnt[b + 1] += cnt[b];
        for (int64_t t = 0; t < n; t++) { int64_t d = cnt[(key[t] >> sh) & 255]++; tk[d] = key[t]; ti[d] = idx[t]; }
        memcpy(key, tk, n * 4); memcpy(idx, ti, n * 4);
    }
}
/* merge: N entries (keys, vals with stride N) -> sorted unique, summed mod p, all-zero entries dropped.
   Returns n_out; writes out_keys[n_out], out_vals with stride n_out (caller allocates N-capacity buffers). */
int64_t merge(int64_t N, const uint32_t *keys, const uint32_t *vals, int P, const uint32_t *primes,
              uint32_t *out_keys, uint32_t *out_vals) {
    uint32_t *k = malloc(N * 4), *ix = malloc(N * 4), *tk = malloc(N * 4), *ti = malloc(N * 4);
    for (int64_t t = 0; t < N; t++) { k[t] = keys[t]; ix[t] = (uint32_t)t; }
    radix_sort(k, ix, tk, ti, N);
    uint64_t *acc = malloc(sizeof(uint64_t) * 2 * P);
    int64_t nout = 0, t = 0;
    /* first pass writes into tmp with stride N, then compact to stride nout */
    uint32_t *tmpv = malloc((size_t)N * 2 * P * 4);
    while (t < N) {
        uint32_t key = k[t]; for (int c = 0; c < 2 * P; c++) acc[c] = 0;
        while (t < N && k[t] == key) {
            uint32_t s = ix[t];
            for (int j = 0; j < P; j++) for (int c = 0; c < 2; c++) {
                uint64_t a = acc[2 * j + c] + vals[(size_t)(2 * j + c) * N + s];
                acc[2 * j + c] = a >= primes[j] ? a - primes[j] : a; }
            t++;
        }
        int nz = 0; for (int c = 0; c < 2 * P; c++) nz |= acc[c] != 0;
        if (nz) { out_keys[nout] = key; for (int c = 0; c < 2 * P; c++) tmpv[(size_t)c * N + nout] = (uint32_t)acc[c]; nout++; }
    }
    for (int c = 0; c < 2 * P; c++) memcpy(out_vals + (size_t)c * nout, tmpv + (size_t)c * N, nout * 4);
    free(k); free(ix); free(tk); free(ti); free(acc); free(tmpv);
    return nout;
}
/* phase multiply by i^e (e in 0..3) of residue pair (re, im) mod p */
static inline void iphase(uint32_t re, uint32_t im, int e, uint32_t p, uint32_t *ore, uint32_t *oim) {
    uint32_t nre = re ? p - re : 0, nim = im ? p - im : 0;
    switch (e & 3) { case 0: *ore = re; *oim = im; break; case 1: *ore = nim; *oim = re; break;
                     case 2: *ore = nre; *oim = nim; break; default: *ore = im; *oim = nre; }
}
/* native theta(a,b) acting on mask m: returns new mask and adds the i-exponent to *e */
static inline uint32_t theta_mask(uint32_t m, int a, int b, int *e) {
    int k = 3 * (b / 2) + a, odd = b & 1; uint32_t mask = (k + odd >= 32) ? 0xffffffffu : ((1u << (k + odd)) - 1u);
    int par = __builtin_popcount(m & mask) & 1;
    *e += (par ? 2 : 0) + (odd ? 1 : 0);
    return m ^ (1u << k);
}
/* K_{a,i}: sum_b (I * sign[i][b]) theta((a+1)%3, b) theta((a+2)%3, perm[i][b]) applied to the vector.
   Generates 16 n entries then merges. Returns n_out. */
int64_t applyK(int64_t n, const uint32_t *keys, const uint32_t *vals, int P, const uint32_t *primes,
               int a, const int *perm_i, const int *sign_i, uint32_t *out_keys, uint32_t *out_vals) {
    int64_t N = 16 * n; uint32_t *gk = malloc(N * 4), *gv = malloc((size_t)N * 2 * P * 4);
    for (int b = 0; b < 16; b++) for (int64_t t = 0; t < n; t++) {
        int e = 1 + (sign_i[b] < 0 ? 2 : 0);
        uint32_t m = theta_mask(keys[t], (a + 2) % 3, perm_i[b], &e);
        m = theta_mask(m, (a + 1) % 3, b, &e);
        int64_t d = b * n + t; gk[d] = m;
        for (int j = 0; j < P; j++) {
            uint32_t r, q; iphase(vals[(size_t)(2 * j) * n + t], vals[(size_t)(2 * j + 1) * n + t], e, primes[j], &r, &q);
            gv[(size_t)(2 * j) * N + d] = r; gv[(size_t)(2 * j + 1) * N + d] = q; }
    }
    int64_t nout = merge(N, gk, gv, P, primes, out_keys, out_vals);
    free(gk); free(gv); return nout;
}
/* single theta (a,b): bijective on masks, output unsorted; caller sorts. */
void applyTheta(int64_t n, const uint32_t *keys, const uint32_t *vals, int P, const uint32_t *primes, int a, int b,
                uint32_t *out_keys, uint32_t *out_vals) {
    for (int64_t t = 0; t < n; t++) {
        int e = 0; out_keys[t] = theta_mask(keys[t], a, b, &e);
        for (int j = 0; j < P; j++) {
            uint32_t r, q; iphase(vals[(size_t)(2 * j) * n + t], vals[(size_t)(2 * j + 1) * n + t], e, primes[j], &r, &q);
            out_vals[(size_t)(2 * j) * n + t] = r; out_vals[(size_t)(2 * j + 1) * n + t] = q; }
    }
}
/* inner <u,w> = sum conj(u) w over the common sorted support; out[2j] = Re, out[2j+1] = Im residues. */
void inner(int64_t nu, const uint32_t *ku, const uint32_t *vu, int64_t nw, const uint32_t *kw, const uint32_t *vw,
           int P, const uint32_t *primes, uint64_t *out) {
    for (int j = 0; j < P; j++) {
        uint64_t p = primes[j], re = 0, im = 0; int64_t x = 0, y = 0;
        while (x < nu && y < nw) {
            if (ku[x] < kw[y]) x++; else if (ku[x] > kw[y]) y++;
            else {
                uint64_t a = vu[(size_t)(2 * j) * nu + x], b = vu[(size_t)(2 * j + 1) * nu + x];
                uint64_t c = vw[(size_t)(2 * j) * nw + y], d = vw[(size_t)(2 * j + 1) * nw + y];
                re = (re + a * c % p) % p; re = (re + b * d % p) % p;          /* Re: ac + bd */
                im = (im + a * d % p) % p; im = (im + (p - b * c % p)) % p;     /* Im: ad - bc */
                x++; y++;
            }
        }
        out[2 * j] = re; out[2 * j + 1] = im;
    }
}
/* General bilinear sum: sum_t coef_t theta(D1_t, b1_t) theta(D2_t, b2_t) w (theta(D2,b2) applied first),
   coef_t arbitrary integers (reduced mod p). Generates nterms * n entries, then merges. */
int64_t applyBil(int64_t n, const uint32_t *keys, const uint32_t *vals, int P, const uint32_t *primes, int nterms,
                 const int *D1, const int *b1, const int *D2, const int *b2, const int64_t *coef,
                 uint32_t *out_keys, uint32_t *out_vals) {
    int64_t N = (int64_t)nterms * n; uint32_t *gk = malloc(N * 4), *gv = malloc((size_t)N * 2 * P * 4);
    for (int tt = 0; tt < nterms; tt++) for (int64_t t = 0; t < n; t++) {
        int e = 0;
        uint32_t m = theta_mask(keys[t], D2[tt], b2[tt], &e);
        m = theta_mask(m, D1[tt], b1[tt], &e);
        int64_t d = (int64_t)tt * n + t; gk[d] = m;
        for (int j = 0; j < P; j++) {
            uint32_t r, q; iphase(vals[(size_t)(2 * j) * n + t], vals[(size_t)(2 * j + 1) * n + t], e, primes[j], &r, &q);
            int64_t c = coef[tt] % (int64_t)primes[j]; if (c < 0) c += primes[j];
            gv[(size_t)(2 * j) * N + d] = (uint32_t)((uint64_t)r * (uint64_t)c % primes[j]);
            gv[(size_t)(2 * j + 1) * N + d] = (uint32_t)((uint64_t)q * (uint64_t)c % primes[j]); }
    }
    int64_t nout = merge(N, gk, gv, P, primes, out_keys, out_vals);
    free(gk); free(gv); return nout;
}
