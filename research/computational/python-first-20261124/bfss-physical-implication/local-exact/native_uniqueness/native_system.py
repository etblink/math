"""FIXED52 seed uniqueness in Lean's NATIVE Fock basis (evidence C, exact).

Why native: Lean's Fermion 2 is EuclideanSpace C (Fin 2^24) and its Majoranas act on coordinate basis vectors by the
native Jordan-Wigner rule of o5_mass_native_check/ops.py (Theta_{b,c}|m> = s * i^odd |m xor 2^k>, k = 3*(b//2)+c,
odd = b%2, s = (-1)^popcount(m & (2^(k+odd)-1))). No adapted vacuum or adapted basis is needed.

Generators (integer-scaled, so all coefficients are Gaussian integers):
  G_i = sum_c sum_a (gamma_i gamma_8)_{a,pi(a)} Theta_{a,c} Theta_{pi(a),c},  i = 0..7   (Lean planeK M i = G_i / 8)
  C_c = sum_s Theta_{s,c+1} Theta_{s,c+2},  c = 1, 2      (Lean colour generator c = (sqrt2/2) C_c)
  torus T_(i,j) = plane (i,j) bilinear for (0,7), (1,3), (2,5), (4,6): the gamma products are xor-1 permutations, so
  these are DIAGONAL on native basis states. Each T_(i,j) is proportional to [G_i, G_j] (Clifford), so it annihilates
  every common null vector of the G_i.
Equations: for a vector v supported on the zero-weight native states Z, the coefficient of every output basis state
in G v (G among the 10 generators) is a linear form in (v_m)_{m in Z} with Gaussian-integer coefficients.
Outputs: system statistics, exact ring check, exact check that the qualified integer seed lies in Z and satisfies every
equation over Z[i] (no reduction), and the equations mod p as a pickle for elimination."""
import os, sys, json, time, pickle, hashlib
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, '..', 'o5_mass_native_check'))
from ops import perm, sign, load_seed
OUT = sys.argv[1]; os.makedirs(OUT, exist_ok=True)
for i in range(9):
    x = perm[i][0] ^ 0
    assert all(perm[i][b] == b ^ x for b in range(16)), i
XOR = [perm[i][0] for i in range(9)]
def gamma_entry(i, a): return sign[i][a]                  # gamma_i[a, a xor XOR[i]]
def plane_terms(i, j):
    # (gamma_i gamma_j)_{a, b} with b = a xor XOR[i] xor XOR[j]
    out = []
    for a in range(16):
        mid = a ^ XOR[i]; b = mid ^ XOR[j]
        out.append((gamma_entry(i, a) * gamma_entry(j, mid), a, b))
    return out
def bilinear(pairs):   # pairs: list of (coef, (spin, colour), (spin, colour))
    return [(c, x, y) for c, x, y in pairs if c]
GENS = {f'G{i}': bilinear([(co, (a, c), (b, c)) for co, a, b in plane_terms(i, 8) for c in range(3)]) for i in range(8)}
for cc in (1, 2):
    GENS[f'C{cc}'] = bilinear([(1, (s, (cc + 1) % 3), (s, (cc + 2) % 3)) for s in range(16)])
if os.environ.get('GENSET') == 'all':
    # all 36 planes and all 3 colour generators; the extra ones are commutators of the Lean set (A), so they
    # annihilate every common null vector of the Lean set and add only valid equations
    GENS = {f'P{i}{j}': bilinear([(co, (a, c), (b, c)) for co, a, b in plane_terms(i, j) for c in range(3)])
            for i in range(9) for j in range(i + 1, 9)}
    for cc in range(3):
        GENS[f'C{cc}'] = bilinear([(1, (s, (cc + 1) % 3), (s, (cc + 2) % 3)) for s in range(16)])
TOR = {f'T{i}{j}': bilinear([(co, (a, c), (b, c)) for co, a, b in plane_terms(i, j) for c in range(3)])
       for i, j in ((0, 7), (1, 3), (2, 5), (4, 6))}
BIT = np.int64(1)
def theta(m, ph, b, c):
    k = 3 * (b // 2) + c; odd = b % 2
    s = np.bitwise_count(m & ((BIT << (k + odd)) - 1)).astype(np.int64) & 1
    return m ^ (BIT << k), (ph + 2 * s + odd) % 4
def apply_term(m, x, y):   # Theta_x Theta_y |m>: y first
    m1, p1 = theta(m, np.zeros(len(m), np.int64), y[0], y[1])
    return theta(m1, p1, x[0], x[1])
I4 = [(1, 0), (0, 1), (-1, 0), (0, -1)]      # i^e as Gaussian integer
t0 = time.time(); masks = np.arange(1 << 24, dtype=np.int64)
# torus diagonality and weights (Gaussian integer i^e * coef sums on the diagonal)
wts = []
for nm, terms in TOR.items():
    wre = np.zeros(len(masks), np.int64); wim = np.zeros(len(masks), np.int64)
    for co, x, y in terms:
        mm, ph = apply_term(masks, x, y)
        assert np.all(mm == masks), ('torus term not diagonal', nm)
        for e, (re, im) in enumerate(I4):
            sel = ph == e; wre[sel] += co * re; wim[sel] += co * im
    wts.append((wre, wim))
zero_sel = np.ones(len(masks), bool)
for wre, wim in wts: zero_sel &= (wre == 0) & (wim == 0)
Z = masks[zero_sel]; n = len(Z); idx = {int(m): k for k, m in enumerate(Z)}
print('native zero-weight states', n, round(time.time() - t0), 's', flush=True)
# equations: rows keyed by (generator, output mask)
rows = {}
for gname, terms in GENS.items():
    acc = {}
    for co, x, y in terms:
        mm, ph = apply_term(Z, x, y)
        for k in range(n):
            pass
        for e, (re, im) in enumerate(I4):
            sel = np.nonzero(ph == e)[0]
            for kk, mo in zip(sel.tolist(), mm[sel].tolist()):
                d = acc.setdefault(mo, {}); a = d.get(kk, (0, 0)); d[kk] = (a[0] + co * re, a[1] + co * im)
    for mo, d in acc.items():
        r = sorted((k, v) for k, v in d.items() if v != (0, 0))
        if r: rows[(gname, mo)] = r
print('equations', len(rows), 'nonzeros', sum(len(r) for r in rows.values()), round(time.time() - t0), 's', flush=True)
# exact ring and size
maxabs = max(max(abs(v[0]), abs(v[1])) for r in rows.values() for _, v in r)
# exact seed check over Z[i]
seed = load_seed(os.path.join(here, '..', '..', '..', 'bfss-seed-transport', 'source_seed_integer.npz'))
off = [m for m in seed if m not in idx]
viol = 0
for key, r in rows.items():
    sr = si = 0
    for k, (a, b) in r:
        x, y = seed.get(int(Z[k]), (0, 0)); sr += a * x - b * y; si += a * y + b * x
    viol += (sr != 0 or si != 0)
summary = {'basis': 'native (Lean Fermion 2 coordinates)', 'generators': list(GENS), 'torus': list(TOR),
           'zero_weight_states': n, 'equations': len(rows), 'equation_nonzeros': sum(len(r) for r in rows.values()),
           'coefficient_ring': 'Gaussian integers Z[i] (no denominators)', 'max_abs_coefficient_component': maxabs,
           'seed_states': len(seed), 'seed_states_outside_zero_weight': len(off), 'equations_violated_by_seed_exact_Zi': viol,
           'seconds': round(time.time() - t0)}
print(json.dumps(summary), flush=True)
keys = sorted(rows); P_ = 2147483497; I_P = None
for cand in range(2, 10 ** 6):
    z = pow(cand, (P_ - 1) // 4, P_)
    if z * z % P_ == P_ - 1: I_P = z; break
rows_p = [[(k, (a + b * I_P) % P_) for k, (a, b) in rows[key]] for key in keys]
rows_p = [[(k, v) for k, v in r if v] for r in rows_p]
pickle.dump({'P': P_, 'I_P': I_P, 'Z': Z, 'keys': keys, 'rows_zi': [rows[k] for k in keys], 'rows_p': rows_p}, open(os.path.join(OUT, 'native_system.pkl'), 'wb'))
summary['I_P'] = I_P
json.dump(summary, open(os.path.join(here, 'native_system_summary' + ('_all' if os.environ.get('GENSET') == 'all' else '') + '.json'), 'w'), indent=1)
