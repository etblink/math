"""Floating point. FORMALIZATION_PLAN_EVEN_LABELS_2026_12_28.md, stage 2: the explicit vector of type (l,1,0,0) does not vanish at rank one.
On the 256-dimensional module of the light fermions N_a (squares 1/2): s0 = the line fixed by Spin(8)_n; M(a,b,c) = sum gamma^{abc}_{uv} N_u N_v.
|M(n,a,b) s0|^2 = 16 for unit a, b orthogonal to n and to each other."""
import os, re, subprocess, itertools, numpy as np
K = os.path.join(subprocess.check_output(['git', '-C', os.path.dirname(os.path.abspath(__file__)), 'rev-parse', '--show-toplevel'], text=True).strip(), 'lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean')
t = open(K).read()
def table(name):
    b = t[t.index('private def ' + name):]; b = b[:b.index('/--', 10)] if '/--' in b[10:] else b
    return [[int(v) for v in re.findall(r'-?\d+', m)] for m in re.findall(r'!\[([^\]]*)\]', b)][:9]
g = np.zeros((9, 16, 16))
for k, (p, s) in enumerate(zip(table('perm'), table('sign'))): g[k, range(16), p] = s
def toggle(j, odd):
    m = np.zeros((256, 256), complex)
    for b in range(256):
        occ = (b >> j) & 1; m[b ^ (1 << j), b] = (-1)**bin(b & ((1 << j) - 1)).count('1') / np.sqrt(2) * (1 if not odd else (1j if not occ else -1j))
    return m
N = [toggle(a // 2, a % 2) for a in range(16)]
quad = lambda M: sum(M[a, b] * N[a] @ N[b] for a in range(16) for b in range(16) if M[a, b])
sign = lambda p: 1 if p in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
g3 = lambda *i: sum(sign(p) * g[i[p[0]]] @ g[i[p[1]]] @ g[i[p[2]]] for p in itertools.permutations(range(3))) / 6
C = sum((lambda x: x.conj().T @ x)(quad(g[i] @ g[j]) / 4) for i in range(8) for j in range(i)); w, v = np.linalg.eigh(C)
assert (w < 1e-9).sum() == 1
for a, b in itertools.combinations(range(8), 2): assert abs(np.linalg.norm(quad(g3(8, a, b)) @ v[:, 0])**2 - 16) < 1e-9
print('PASS: one fixed line; |M(n,a,b) s0|^2 = 16 for all 28 pairs')
