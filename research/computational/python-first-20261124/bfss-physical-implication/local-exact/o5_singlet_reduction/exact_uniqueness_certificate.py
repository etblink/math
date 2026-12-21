"""Exact certificate: the Spin(9) x SO(3)_colour invariant subspace of the 2^24-dim FIXED52 fermion Fock space
has dimension exactly 1, and the frozen seed spans it (evidence C, exact; plus standard theorems, A).

Upper bound (this script), computed over F_p, p = 2147483497 = 1 mod 8, via the ring map
Z[i, sqrt2, 1/2] -> F_p (i -> i_p, sqrt2 -> r_p). For a matrix over that ring, rank over F_p <= rank over
K = Q(i, sqrt2), so an F_p nullity bounds the K (hence C) nullity from above.
 (1) Exact adapted modes: u_P = c_P g_P with g_P Gaussian-integer vectors (2 sqrt2 v and sqrt2 e_m), checked
     exactly: J g = i g, Spin(6)/Spin(3) torus weights, Hermitian orthogonality, bilinear isotropy.
 (2) Howe model: Spin(6)-singlet Fock sector at n = 4k = Phi'(Cartan component of Sym^4(Lambda^k C^6)).
     [A: Phi' is u(6)-equivariant and nonzero on each irreducible Cartan component (Schur: injective);
     dimension equality with the Spin(6)-singlet sector is the skew Howe duality / exact character count
     (1,126,1764,4116,1764,126,1), so Phi' is onto.] The Cartan component is ker(C2 - c(4^k)) (the gl6
     Casimir strictly separates it among the components of Sym^4(Lambda^k)).
 (3) Unknowns: coefficients of weight-zero monomials of Sym^4(Lambda^k C^6), k = 0..6. Conditions: the
     6 Spin(3) and colour generators (model derivations), C2 - c(4^k), and G_03 Phi' = 0 (one Spin(9)-mixing
     generator, in Fock coordinates). Every Spin(9) x SO(3) invariant gives a solution (invariants are
     Spin(6)-singlets of torus weight zero), so dim(invariants) <= F_p nullity of the system.
Lower bound: seed_invariance.py (exact integer arithmetic): the nonzero frozen seed is annihilated by all
36 so(9) and 3 colour generators, hence (connected groups) invariant. Together: dimension exactly 1."""
import os, sys, json, itertools, math, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
sys.argv = [sys.argv[0], '../o5_mass_native_check']
from howe_model import U, MODES, ELL, G, perm, sign, lam_basis
P_ = 2147483497; I_P = 1731803418; R_P = 974023842
assert I_P * I_P % P_ == P_ - 1 and R_P * R_P % P_ == 2
inv = lambda a: pow(a % P_, P_ - 2, P_)
# ---------- (1) exact adapted modes ----------
Gi = [np.array([[sign[i][b] if perm[i][b] == c else 0 for c in range(16)] for b in range(16)], dtype=object) for i in range(9)]
J = Gi[0].dot(Gi[1]).dot(Gi[2])
def gmatvec(M, v): return [sum(M[r][c] * v[c][0] for c in range(16)) for r in range(16)], [sum(M[r][c] * v[c][1] for c in range(16)) for r in range(16)]
colour_int = {0: [(1, 0), (0, 0), (0, 0)], 1: [(0, 0), (1, 0), (0, 1)], -1: [(0, 0), (1, 0), (0, -1)]}   # sqrt2 * e_m (m != 0)
modes = []
for P, (A, l) in enumerate(MODES):
    rho, m = ELL[l]
    c = (1 / (2 * math.sqrt(2))) * (1 / math.sqrt(2) if m != 0 else 1.0)
    g48 = U[:, P] / c
    spin = g48[16 * (0 if m == 0 else 1): 16 * (0 if m == 0 else 1) + 16] / (1 if m == 0 else 1)
    s = [(int(round(z.real)), int(round(z.imag))) for z in spin]
    assert np.abs(spin - np.array([complex(a, b) for a, b in s])).max() < 1e-9
    col = colour_int[m]
    g = [(cr * a - ci * b, cr * b + ci * a) for (cr, ci) in col for (a, b) in s]     # kron(colour, spin)
    assert np.abs(g48 - np.array([complex(a, b) for a, b in g])).max() < 1e-9
    # exact checks on the spin part: J s = i s, torus weights
    Jr, Ji = gmatvec(J, s); assert all(Jr[k] == -s[k][1] and Ji[k] == s[k][0] for k in range(16))
    modes.append({"A": A, "l": l, "m": m, "s": s, "g": g})
for P, Q in itertools.product(range(24), repeat=2):
    gp, gq = modes[P]["g"], modes[Q]["g"]
    herm = (sum(a * c + b * d for (a, b), (c, d) in zip(gp, gq)), sum(a * d - b * c for (a, b), (c, d) in zip(gp, gq)))
    want = (8 * (2 if modes[P]["m"] != 0 else 1), 0) if P == Q else (0, 0)
    assert herm == want, (P, Q, herm)
    bil = (sum(a * c - b * d for (a, b), (c, d) in zip(gp, gq)), sum(a * d + b * c for (a, b), (c, d) in zip(gp, gq)))
    assert bil == (0, 0), (P, Q)
def to_p(z): return (z[0] + z[1] * I_P) % P_
cP = [inv(2 * R_P) * (inv(R_P) if mo["m"] != 0 else 1) % P_ for mo in modes]
u = [[cP[P] * to_p(z) % P_ for z in modes[P]["g"]] for P in range(24)]
ubar = [[cP[P] * to_p((z[0], -z[1])) % P_ for z in modes[P]["g"]] for P in range(24)]
b = [[R_P * x % P_ for x in u[P]] for P in range(24)]; bbar = [[R_P * x % P_ for x in ubar[P]] for P in range(24)]
# ---------- generators as 48x48 integer matrices ----------
def spin_gen(p, q):
    A = np.zeros((48, 48), dtype=object); g = Gi[p].dot(Gi[q])
    for c in range(3): A[16*c:16*c+16, 16*c:16*c+16] = g
    return A
def col_gen(a):
    A = np.zeros((48, 48), dtype=object)
    for bb in range(16): A[16*((a+1)%3) + bb, 16*((a+2)%3) + bb] = 1
    return A
def bil_form(X, A, Y):  # sum_xy X[x] A_xy Y[y] mod p
    nz = [(x, y, int(A[x, y])) for x in range(48) for y in range(48) if A[x, y] != 0]
    return sum(X[x] * v % P_ * Y[y] for x, y, v in nz) % P_
def h_of(A):
    AA = A - A.T; h = [[2 * bil_form(ubar[P], AA, u[Q]) % P_ for Q in range(24)] for P in range(24)]
    # flavour structure: h = h6 (x) 1_4 exactly mod p; pair terms antisymmetrised vanish
    h6 = [[h[l][lp] for lp in range(6)] for l in range(6)]
    for P in range(24):
        for Q in range(24):
            AP, lP = divmod(P, 6); AQ, lQ = divmod(Q, 6)
            assert h[P][Q] == (h6[lP][lQ] if AP == AQ else 0), "flavour structure"
            assert (bil_form(u[P], A, u[Q]) - bil_form(u[Q], A, u[P])) % P_ == 0, "pair terms"
    return h6
gens = {f"S{p}{q}": h_of(spin_gen(p, q)) for p, q in [(0, 1), (1, 2), (2, 0)]}
gens.update({f"C{a}": h_of(col_gen(a)) for a in range(3)})
# ---------- (2,3) model: Sym^4(Lambda^k C^6) mod p ----------
wS = [ELL[l][0] for l in range(6)]; wC = [ELL[l][1] for l in range(6)]
def lam_op(h, k):
    B = lam_basis(k); idx = {s: n for n, s in enumerate(B)}; out = {}
    for n, s in enumerate(B):
        for lp in s:
            sg1 = (-1) ** sum(1 for t in s if t < lp); rest = [t for t in s if t != lp]
            for l in range(6):
                if h[l][lp] % P_ == 0 or l in rest: continue
                sg2 = (-1) ** sum(1 for t in rest if t < l)
                key = (idx[tuple(sorted(rest + [l]))], n); out[key] = (out.get(key, 0) + h[l][lp] * sg1 * sg2) % P_
    return out
def sym_apply(Lm, k, basis, idx, vec):  # derivation action on a sparse model vector {monomial index: coeff}
    cols = {}
    for (r, c), v in Lm.items(): cols.setdefault(c, []).append((r, v))
    out = {}
    for n, x in vec.items():
        mono = basis[n]
        for j in range(4):
            for r, v in cols.get(mono[j], []):
                mm = idx[tuple(sorted(mono[:j] + (r,) + mono[j+1:]))]; out[mm] = (out.get(mm, 0) + x * v) % P_
    return {k_: v for k_, v in out.items() if v}
def rank_and_kernel(rows, ncols):
    M = np.array(rows, dtype=np.int64) % P_ if rows else np.zeros((0, ncols), np.int64)
    piv = []; r = 0
    for c in range(ncols):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        pr = r + nz[0]; M[[r, pr]] = M[[pr, r]]
        M[r] = M[r] * inv(int(M[r, c])) % P_
        others = np.nonzero(M[:, c])[0]; others = others[others != r]
        if len(others): M[others] = (M[others] - (M[others, c][:, None] * M[r][None, :]) % P_) % P_
        piv.append(c); r += 1
        if r == M.shape[0]: break
    free = [c for c in range(ncols) if c not in piv]
    ker = []
    for f in free:
        v = np.zeros(ncols, np.int64); v[f] = 1
        for i, pc in enumerate(piv): v[pc] = (-M[i, f]) % P_
        ker.append(v)
    return len(piv), ker
E = {(l, lp): [[1 if (a, b) == (l, lp) else 0 for b in range(6)] for a in range(6)] for l in range(6) for lp in range(6)}
model_kernels = {}; report = {"prime": P_, "sectors": {}}
for k in range(7):
    lamB = lam_basis(k); basis = list(itertools.combinations_with_replacement(range(len(lamB)), 4)); idx = {m: n for n, m in enumerate(basis)}
    wsub = [(sum(wS[l] for l in s), sum(wC[l] for l in s)) for s in lamB]
    zero = [n for n, m in enumerate(basis) if sum(wsub[j][0] for j in m) == 0 and sum(wsub[j][1] for j in m) == 0]
    zpos = {n: t for t, n in enumerate(zero)}
    Lg = {name: lam_op(h, k) for name, h in gens.items()}
    LE = {key: lam_op(h, k) for key, h in E.items()}
    top = sum(4 * (4 + 6 + 1 - 2 * i) for i in range(1, k + 1))
    rows = []
    for name, Lm in Lg.items():
        imgs = [sym_apply(Lm, k, basis, idx, {n: 1}) for n in zero]
        keys = sorted({r for im in imgs for r in im})
        for r in keys: rows.append([im.get(r, 0) for im in imgs])
    # Casimir C2 = sum E_ll' E_l'l on weight-zero columns, minus top
    imgs = []
    for n in zero:
        acc = {}
        for (l, lp) in E:
            t = sym_apply(LE[l, lp], k, basis, idx, sym_apply(LE[lp, l], k, basis, idx, {n: 1}))
            for r, v in t.items(): acc[r] = (acc.get(r, 0) + v) % P_
        acc[n] = (acc.get(n, 0) - top) % P_
        imgs.append({r: v for r, v in acc.items() if v})
    keys = sorted({r for im in imgs for r in im})
    for r in keys: rows.append([im.get(r, 0) for im in imgs])
    rk, ker = rank_and_kernel(rows, len(zero))
    model_kernels[k] = (basis, zero, ker)
    report["sectors"][k] = {"sym4_dim": len(basis), "weight_zero_monomials": len(zero), "Fp_nullity": len(ker), "casimir_top": top}
    print("sector", k, report["sectors"][k], flush=True)
# ---------- G03 in Fock coordinates on Phi'(kernel vectors) ----------
MIX = os.environ.get("O5_MIX", "0,3"); G03 = spin_gen(*[int(t) for t in MIX.split(",")])   # control: "0,1" (non-mixing)
terms = []
for (s1, X1), (s2, X2) in itertools.product([(False, b), (True, bbar)], repeat=2):
    for p_ in range(24):
        for q_ in range(24):
            c = bil_form(X1[p_], G03, X2[q_])
            if c: terms.append((c, [(s1, p_), (s2, q_)]))
def apply_ops(state, coef, ops):
    m, c = state, coef
    for dag, P in reversed(ops):
        bit = (m >> P) & 1
        if dag == bool(bit): return None
        if bin(m & ((1 << P) - 1)).count('1') & 1: c = (-c) % P_
        m ^= (1 << P)
    return m, c
def phi_vec(k, basis, x):
    lamB = lam_basis(k); out = {}; i24 = inv(24)
    for n, val in x.items():
        mono = basis[n]
        for sig in itertools.permutations(range(4)):
            ops = [(True, 6 * A + l) for A in range(4) for l in lamB[mono[sig[A]]]]
            r = apply_ops(0, val * i24 % P_, ops)
            if r: out[r[0]] = (out.get(r[0], 0) + r[1]) % P_
    return {m: c for m, c in out.items() if c}
images = []
for k in range(7):
    basis, zero, ker = model_kernels[k]
    for v in ker:
        x = {zero[t]: int(v[t]) for t in np.nonzero(v)[0]}
        fv = phi_vec(k, basis, x); img = {}
        for c, ops in terms:
            for m, val in fv.items():
                r = apply_ops(m, val * c % P_, ops)
                if r: img[r[0]] = (img.get(r[0], 0) + r[1]) % P_
        images.append({m: c for m, c in img.items() if c})
    print("G03 images done for sector", k, flush=True)
keys = sorted({m for im in images for m in im})
rk, ker = rank_and_kernel([[im.get(m, 0) for im in images] for m in keys], len(images))
report.update({"model_invariant_dims_Fp": [report["sectors"][k]["Fp_nullity"] for k in range(7)], "total_candidates": len(images),
               "G03_rank_Fp": rk, "final_Fp_nullity": len(ker),
               "conclusion": "dim_C (Fock)^{Spin(9) x SO(3)} <= %d; with the exact seed annihilation (>= 1) it is exactly 1" % len(ker)})
print(json.dumps({k_: report[k_] for k_ in ("model_invariant_dims_Fp", "total_candidates", "G03_rank_Fp", "final_Fp_nullity", "conclusion")}, indent=1))
report["mixing_generator"] = MIX
json.dump(report, open(os.path.join(here, "exact_uniqueness_certificate_result.json" if MIX == "0,3" else f"exact_uniqueness_control_{MIX.replace(',', '')}.json"), "w"), indent=1)
