"""Check (16 i) Zn = 16 i Z_trial on a vector: native-convention sparse Fock operators (exact)."""
import sys; sys.path.insert(0, '/home/claude/o5')
from ops import perm, sign, theta, acc, clean, lin, K, load_seed
import itertools, random
v = load_seed(sys.argv[1])
g = [[[0]*16 for _ in range(16)] for _ in range(9)]
for i in range(9):
    for b in range(16): g[i][b][perm[i][b]] = sign[i][b]
def mm(A, B): return [[sum(A[r][k]*B[k][c] for k in range(16)) for c in range(16)] for r in range(16)]
# 2*gammaTwo = g_i g_j - g_j g_i (integers)
g2x2 = [[None]*9 for _ in range(9)]
for i in range(9):
    for j in range(9):
        P, Q = mm(g[i], g[j]), mm(g[j], g[i])
        g2x2[i][j] = [[P[r][c]-Q[r][c] for c in range(16)] for r in range(16)]
eps = {}
for a, b, c in itertools.product(range(3), repeat=3):
    s = 0
    if (a, b, c) in [(0,1,2),(1,2,0),(2,0,1)]: s = 1
    if (a, b, c) in [(0,2,1),(2,1,0),(1,0,2)]: s = -1
    eps[a, b, c] = s
random.seed(5)
x = [[random.randint(-2, 2) for _ in range(3)] for _ in range(9)]
# t-operator with real integer coefficient
def tvec(w, A, b): return theta(w, A, b)
# dB_{(k,D)} alpha in t-normalisation: 1/2 f gamma2 (...) theta = 1/2 * sqrt2 eps * (1/2) g2x2 * (1/sqrt2) t = (1/4) eps g2x2 (...) t
# Tn_{alpha,(k,D)} = sum_c gamma^k_{alpha c} t_c^D
# LHS = sum_{k,D} sum_alpha Tn (dB w); we accumulate 4*LHS to stay integral.
out = {}
for k in range(9):
    for D in range(3):
        for al in range(16):
            # dB_{(k,D),al} w * 4
            dB = {}
            for i in range(9):
                for j in range(9):
                    M2 = g2x2[i][j]
                    if not any(M2[al]): continue
                    for A in range(3):
                        for B in range(3):
                            for C in range(3):
                                e = eps[A, B, C]
                                if not e: continue
                                coef = (x[j][C] if (i == k and B == D) else 0) + (x[i][B] if (j == k and C == D) else 0)
                                if not coef: continue
                                for b in range(16):
                                    if M2[al][b]: acc(dB, tvec(v, A, b), e*M2[al][b]*coef)
            dB = clean(dB)
            if not dB: continue
            for c in range(16):
                if g[k][al][c]: acc(out, tvec(dB, D, c), g[k][al][c])
lhs4 = clean(out)   # = 4 * sum Tn dB v
# RHS: 16 i Z v with Z = sum x_{jC} K_{C j}; K includes the factor i; so 4*16 i Z v
z = lin(*[(x[j][C], K(v, C, j)) for j in range(9) for C in range(3) if x[j][C]])
rhs4 = {m: (-64*b, 64*a) for m, (a, b) in z.items()}   # multiply by 64 i
rhs4 = clean(rhs4)
print('lhs terms', len(lhs4), 'rhs terms', len(rhs4), 'equal', lhs4 == rhs4)
if lhs4 != rhs4:
    k0 = next(iter(rhs4)); print('sample', k0, lhs4.get(k0), rhs4[k0])
    ratios = {(lhs4.get(m,(0,0)), rhs4[m]) for m in list(rhs4)[:5]}; print(ratios)
