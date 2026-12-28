"""Numerical experiment, double precision, not a proof. Step E1d of PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md.

f = exp(ikr) exp(-G) Z is the trial function of RIS1 where its cut-off is 1 (Z = p(Y/r) s, s the real seed, on the full 2^24-dimensional
fermion space). N_b(x) = sum gamma^i_{bc} x_i^A theta^A_c / r. Tested: Q_b (W f) = k N_b W f + O(1/r), for W = 1 and W = N_a.
Points: x = r e_8 (x) c_0 + y, y transverse (8 x 2, colour orthogonal to c_0), y = fixed Gaussian sample * (2 sqrt2 r)^(-1/2), the width of exp(-2G);
turned into the frame where x = sigma_1 e_8 c_0 + sigma_2 e_0 c_1 + sigma_3 e_1 c_2. Derivatives of f are exact: 24 directions by covariance
(generators of rotations and colour applied to f), 3 by forward differentiation of the filter.
Also: is the light state the (n n - 1/9)-state of 44? Then S_ij f -> 0 for i, j orthogonal to n and |S_8j f|^2/|f|^2 -> 9/4 (S from the N's).
Control: the charge with the sign of its potential term reversed.
Usage: python3 first_order_charges.py OUT.json"""
import re, sys, os, json, time, ctypes, subprocess, tempfile, numpy as np
K = os.path.join(subprocess.check_output(['git', '-C', os.path.dirname(os.path.abspath(__file__)), 'rev-parse', '--show-toplevel'], text=True).strip(), 'lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/')
D = 1 << 24
C = r'''
#include <complex.h>
typedef double complex Z; typedef float complex F; enum{N=1<<24};
static inline double par(unsigned m,int b){return __builtin_parity(m&((1u<<b)-1))?-1.:1.;}
/* out += sum_k c_k theta_{b1} theta_{b2} in  (b2 < 0: one theta). Mode b = (spin label a, colour A): bit 3(a/2)+A, odd = a&1; theta^2 = 1/2. */
void ops(Z*restrict out,const Z*restrict in,int K,const int*b1,const int*o1,const int*b2,const int*o2,const Z*c){
 Z t[64][2][2]; unsigned mk[64]; for(int k=0;k<K;k++){ mk[k]=(1u<<b1[k])^(b2[k]<0?0:1u<<b2[k]);
  for(int p=0;p<2;p++)for(int q=0;q<2;q++){ /* p, q: occupation before theta_{b1}, theta_{b2} */
   Z f1=o1[k]?(p?-I:I):1, f2=b2[k]<0?1:(o2[k]?(q?-I:I):1); t[k][p][q]=c[k]*f1*f2*(b2[k]<0?0.70710678118654752440:0.5);} }
 #pragma omp parallel for schedule(static)
 for(unsigned m=0;m<N;m++){ Z s=0; for(int k=0;k<K;k++){ unsigned cc=m^mk[k],d=cc; double sg=1; int q=0;
   if(b2[k]>=0){q=(cc>>b2[k])&1; sg=par(cc,b2[k]); d=cc^(1u<<b2[k]);}
   int p=(d>>b1[k])&1; s+=t[k][p][q]*(sg*par(d,b1[k]))*in[cc]; } out[m]+=s; } }
void axpy(Z*restrict o,const Z*restrict x,const Z*a){
 #pragma omp parallel for
 for(unsigned m=0;m<N;m++)o[m]+=*a*x[m];}
void axpyf(Z*restrict o,const F*restrict x,const Z*a){
 #pragma omp parallel for
 for(unsigned m=0;m<N;m++)o[m]+=*a*x[m];}
double nrm2(const Z*x){double s=0;
 #pragma omp parallel for reduction(+:s)
 for(unsigned m=0;m<N;m++)s+=creal(x[m])*creal(x[m])+cimag(x[m])*cimag(x[m]); return s;}
'''
d = tempfile.mkdtemp(); open(d + '/o.c', 'w').write(C); subprocess.run(['gcc', '-O3', '-march=native', '-ffast-math', '-fopenmp', '-shared', '-fPIC', d + '/o.c', '-o', d + '/o.so'], check=True)
L = ctypes.CDLL(d + '/o.so'); L.nrm2.restype = ctypes.c_double
P = lambda a: a.ctypes.data_as(ctypes.c_void_p)
new = lambda: np.zeros(D, np.complex128)
def ops(terms, v, out=None):
    """terms: (coefficient, (a, A), (b, B) or None): sum c theta_a^A theta_b^B v"""
    out = new() if out is None else out
    for s in range(0, len(terms), 64):
        t = terms[s:s + 64]; i = lambda f: np.array([f(x) for x in t], np.int32)
        b1, o1 = i(lambda x: 3 * (x[1][0] // 2) + x[1][1]), i(lambda x: x[1][0] & 1)
        b2, o2 = i(lambda x: -1 if x[2] is None else 3 * (x[2][0] // 2) + x[2][1]), i(lambda x: 0 if x[2] is None else x[2][0] & 1)
        c = np.array([x[0] for x in t], np.complex128); L.ops(P(out), P(v), len(t), P(b1), P(o1), P(b2), P(o2), P(c))
    return out
def add(o, x, a): (L.axpyf if x.dtype == np.complex64 else L.axpy)(P(o), P(x), P(np.array([a], np.complex128)))
nr = lambda v: float(np.sqrt(L.nrm2(P(v))))

t = open(K + 'SU2RealGammaProbe.lean').read()
def table(name):
    b = t[t.index('private def ' + name):]; b = b[:b.index('/--', 10)] if '/--' in b[10:] else b
    return [[int(v) for v in re.findall(r'-?\d+', m)] for m in re.findall(r'!\[([^\]]*)\]', b)][:9]
g = np.zeros((9, 16, 16))
for k, (p, s) in enumerate(zip(table('perm'), table('sign'))): g[k, range(16), p] = s
assert all(np.array_equal(g[i] @ g[j] + g[j] @ g[i], 2 * (i == j) * np.eye(16)) for i in range(9) for j in range(9))
src = open(K + 'BFSSFixed52SeedData.lean').read(); seed = new()
for b, x in enumerate(re.findall(r'"([0-9a-f]*)"', src[src.index('#['):])):
    for k in range(0, len(x), 6): seed[b * 65536 + int(x[k:k + 4], 16)] = int(x[k + 4:k + 6], 16) - 128
seed /= np.sqrt(8072064.)

R2 = np.sqrt(2.); E0 = -8 * R2; AX = [8, 0, 1]                      # frame axes for the colours 0, 1, 2
nz = lambda m: [(a, b, m[a, b]) for a in range(16) for b in range(16) if m[a, b]]
rot = lambda i, j: [(m / 2, (a, A), (b, A)) for a, b, m in nz(g[i] @ g[j]) if a < b for A in range(3)]      # fermion part of the rotation e_j -> e_i
col = lambda A, B: [(1., (a, A), (a, B)) for a in range(16)]
def Yterms(c, s): return [(1j * R2 * s * -m, (a, (c + 2) % 3), (b, (c + 1) % 3)) for a, b, m in nz(g[AX[c]])]
# Y = (i/sqrt2) sum eps_{ACD} x^D gamma theta^A theta^C ; D = c: (A, C) = (c+1, c+2) and minus the reverse, equal terms
def N(b, sg, r): return [(m * sg[A] / r, (c, A), None) for A in range(3) for c, m in [(c, g[AX[A]][b, c]) for c in range(16) if g[AX[A]][b, c]]]
def mul(T, U): return [(x[0] * y[0], x[1], y[1]) for x in T for y in U]

inv = max([nr(ops(rot(i, 8), seed)) for i in range(8)] + [nr(ops(col(0, 1), seed)), nr(ops(col(1, 2), seed))])
print('seed: norm', nr(seed), 'largest |generator s|', inv, flush=True); assert inv < 1e-9
res = {'k': 1.0, 'seed_invariance': inv, 'rows': []}
def run(r0, smp, betas=(0, 5), alphas=(0, 1, 9)):
    t0 = time.time(); y = np.random.default_rng(smp).normal(size=(8, 2)) / np.sqrt(2 * R2 * r0); sv = np.linalg.svd(y, compute_uv=False); sg = [r0, sv[0], sv[1]]
    r = float(np.linalg.norm(sg)); kk = 1.0
    V = sg[0]**2 * sg[1]**2 + sg[0]**2 * sg[2]**2 + sg[1]**2 * sg[2]**2; G = V / (R2 * r)
    Y = [z for c in range(3) for z in Yterms(c, sg[c])]; v = seed.copy(); dv = [new() for _ in range(3)]
    for j in range(1, 17):
        ej = E0 + j * R2; q = 1 / (E0 - ej); w = ops([(z[0] / r,) + z[1:] for z in Y], v)
        for a in range(3):
            u = ops([(z[0] / r,) + z[1:] for z in Y], dv[a]); add(u, dv[a], -ej); ops([(z[0] / r,) + z[1:] for z in Yterms(a, 1.)], v, u); add(u, w, -sg[a] / r**2); u *= q; dv[a] = u
        add(w, v, -ej); w *= q; v = w
    nZ = nr(v); chk = ops([(z[0] / r,) + z[1:] for z in Y], v); add(chk, v, -E0); defect = nr(chk) / nZ
    f = v; De = {}
    for A in range(3):
        o = [x for x in range(3) if x != A]
        dG = 2 * sg[A] * (sg[o[0]]**2 + sg[o[1]]**2) / (R2 * r) - V * sg[A] / (R2 * r**3)
        x = dv[A]; add(x, f, 1j * kk * sg[A] / r - dG); De[AX[A], A] = x.astype(np.complex64)
    for i in range(9):
        if i not in AX:
            for A in range(3): De[i, A] = ops([(z[0] / sg[A],) + z[1:] for z in rot(i, AX[A])], f).astype(np.complex64)
    for A, B in ((0, 1), (0, 2), (1, 2)):
        R, Lc = ops(rot(AX[A], AX[B]), f), ops(col(A, B), f); e = sg[B]**2 - sg[A]**2
        De[AX[A], B] = ((sg[B] * R + sg[A] * Lc) / e).astype(np.complex64); De[AX[B], A] = ((sg[A] * R + sg[B] * Lc) / e).astype(np.complex64)
    Nf = {a: ops(N(a, sg, r), f) for a in set(alphas)}
    gt = lambda i, A, b: [(m, (c, A), None) for c, m in [(c, g[i][b, c]) for c in range(16) if g[i][b, c]]]          # (gamma^i theta^A)_b
    def pot(b): return [(R2 * sg[(A + 1) % 3] * sg[(A + 2) % 3] * m, (c, A), None) for A in range(3) for c, m in [(c, (g[AX[(A + 1) % 3]] @ g[AX[(A + 2) % 3]])[b, c]) for c in range(16)] if m]
    row = {'r': r0, 'sample': smp, 'G': G, 'sqrtV_over_r2': V**.5 / r**2, 'normZ2': nZ**2, 'defect': defect, 'err1': {}, 'err1_control': {}, 'errN': {}}
    for b in betas:
        kin = new()
        for (i, A), x in De.items():
            for c, a, _ in [(-1j * z[0], z[1], None) for z in gt(i, A, b)]: ops([(c, a, None)], x.astype(np.complex128), kin)
        pf = ops(pot(b), f); base = ops([(-kk * z[0],) + z[1:] for z in N(b, sg, r)], f)
        row['err1'][b] = nr(kin + pf + base) / nZ; row['err1_control'][b] = nr(kin - pf + base) / nZ
        for a in alphas:
            o = ops([(-z[0],) + z[1:] for z in N(a, sg, r)], kin)
            for (i, A), x in De.items():
                c = sum((g[i] @ g[AX[A]])[b, a] * sg[A] / r for _ in (0,))
                if c: add(o, x, -1j * c)
            tt = [(-1j / r * z[0],) + z[1:] for i in range(9) for A in range(3) for z in mul(gt(i, A, b), gt(i, A, a))] + [(1j / r * z[0],) + z[1:] for z in mul(N(b, sg, r), N(a, sg, r))]
            ops(tt, f, o); ops(pot(b), Nf[a], o); ops([(-kk * z[0],) + z[1:] for z in N(b, sg, r)], Nf[a], o); row['errN'][f'{b},{a}'] = nr(o) / nZ
    S = lambda i, j: [(m / 2 * z[0],) + z[1:] for a, b, m in nz(g[i] @ g[j]) if a < b for z in mul(N(a, sg, r), N(b, sg, r))]
    row['S_perp'] = [nr(ops(S(i, j), f)) / nZ for i, j in ((0, 1), (2, 3), (0, 5))]; row['S_8j_sq'] = [(nr(ops(S(8, j), f)) / nZ)**2 for j in (0, 3)]
    row['seconds'] = time.time() - t0; res['rows'].append(row); json.dump(res, open(sys.argv[1], 'w'), indent=1); print(json.dumps(row), flush=True)
if __name__ == '__main__':
    for r0, smp in [(8, 1), (32, 1), (128, 1), (512, 1), (32, 2), (128, 2)]: run(float(r0), smp)
