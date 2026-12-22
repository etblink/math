"""[Variant of uniqueness_exact_fp.py: only the 8 star-plane generators (i,8) used by Lean planeK, plus colour.]
Exact upper bound dim(Spin(9) x SU(2) invariants) <= 1 on the 2^24-dim FIXED52 Fock space, without Howe duality or
Casimir separation (evidence C, exact over F_p).

Argument. An invariant vector v is annihilated by the whole Lie algebra so(9) + so(3); hence it has zero weight for the
rank-5 torus (planes 01, 34, 56, 78; colour 0) and is annihilated by every ad(torus)-weight component X_alpha of every
generator (X_alpha is a polynomial in ad(H) applied to X). In the exact adapted Fock basis (modes u_P = c_P g_P of
exact_uniqueness_certificate.py) these are linear equations on the 14,288 zero-weight coefficients, with coefficients in
Z[i, sqrt2, 1/2]. Exact elimination over F_p (p = 2147483497 = 1 mod 8, ring map i -> i_p, sqrt2 -> r_p) by union-find
(each unknown = ratio * root, or zero) shows the F_p solution space has dimension <= 1, i.e. rank_Fp >= n - 1; since
rank over Q(i, sqrt2) >= rank over F_p, the complex solution space has dimension <= 1.
Generators: the 36 so(9) bilinears G_p G_q (each colour) and the 3 colour bilinears, exactly as in the certificate."""
import os, sys, json, itertools, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
src = open(os.path.join(here, "exact_uniqueness_certificate.py")).read()
head = src[:src.index("def bil_form")]
ns = {"__file__": os.path.join(here, "exact_uniqueness_certificate.py")}
exec(compile(head, "euc_head", "exec"), ns)
P_, b, bbar, spin_gen, col_gen = ns["P_"], ns["b"], ns["bbar"], ns["spin_gen"], ns["col_gen"]
BIT = np.int64(1)
def terms_fp(A):
    nz = [(x, y, int(A[x, y])) for x in range(48) for y in range(48) if A[x, y] != 0]
    out = []
    for (s1, X1), (s2, X2) in itertools.product([(False, b), (True, bbar)], repeat=2):
        for p in range(24):
            for q in range(24):
                c = sum(X1[p][x] * v % P_ * X2[q][y] for x, y, v in nz) % P_
                if c: out.append((c, [(s1, p), (s2, q)]))
    return out
def apply_fp(masks, ops):
    m = masks.copy(); keep = np.ones(len(m), bool); sg = np.ones(len(m), np.int64)
    for dag, P in reversed(ops):
        bit = (m >> P) & 1; keep &= (bit == 0) if dag else (bit == 1)
        sg *= 1 - 2 * (np.bitwise_count(m & ((BIT << P) - 1)).astype(np.int64) & 1); m = m ^ (BIT << P)
    return m, sg, keep
gens = [terms_fp(spin_gen(p, 8)) for p in range(8)] + [terms_fp(col_gen(a)) for a in range(3)]   # Lean star planes (i, 8) + colour only
tor = [terms_fp(spin_gen(0, 1)), terms_fp(spin_gen(3, 4)), terms_fp(spin_gen(5, 6)), terms_fp(spin_gen(7, 8)), terms_fp(col_gen(0))]
# mode weights (exact integers mod p of i*weight; read as integers via the diagonal action on 1-particle states)
def diag_val(terms, m):
    outs = {}; mm = np.array([m], np.int64)
    for c, ops in terms:
        o, sg, k = apply_fp(mm, ops)
        if k[0]: outs[int(o[0])] = (outs.get(int(o[0]), 0) + c * int(sg[0])) % P_
    assert all(v == 0 for key, v in outs.items() if key != m), "torus generator not diagonal on the exact adapted basis"
    return outs.get(m, 0)
c0 = [diag_val(H, 0) for H in tor]; assert all(x == 0 for x in c0)
wraw = [[diag_val(H, 1 << P) for H in tor] for P in range(24)]
vals = sorted({x for r in wraw for x in r}); assert len(vals) <= 9, vals          # a few multiples of i_p
masks = np.arange(1 << 24, dtype=np.int64); acc = np.zeros((len(masks), 5), np.int64)
for P in range(24):
    occ = ((masks >> P) & 1).astype(np.int64)
    for j in range(5): acc[:, j] = (acc[:, j] + occ * wraw[P][j]) % P_
zero = masks[np.all(acc == 0, axis=1)]; del acc
n = len(zero); print("zero-weight states", n, flush=True)
def shift(ops):
    s = [0] * 5
    for dag, P in ops:
        for j in range(5): s[j] = (s[j] + (wraw[P][j] if dag else -wraw[P][j])) % P_
    return tuple(s)
rows = []
for g in gens:
    comps = {}
    for c, ops in g:
        sh = shift(ops)
        if all(x == 0 for x in sh): continue
        comps.setdefault(sh, []).append((c, ops))
    for sh, terms in comps.items():
        acc = {}
        for c, ops in terms:
            o, sg, k = apply_fp(zero, ops)
            for j in np.nonzero(k)[0]:
                key = int(o[j]); d = acc.setdefault(key, {}); d[int(j)] = (d.get(int(j), 0) + c * int(sg[j])) % P_
        for d in acc.values():
            r = [(j, v) for j, v in d.items() if v]
            if r: rows.append(r)
print("equations", len(rows), "nonzeros", sum(len(r) for r in rows), flush=True)
parent = list(range(n)); ratio = [1] * n; dead = [False] * n
def find2(u):
    # iterative find with path compression; ratio[u] expresses v_u = ratio[u] * v_parent[u]
    chain = []
    while parent[u] != u: chain.append(u); u = parent[u]
    root = u; r = 1
    for x in reversed(chain):
        r = r * ratio[x] % P_; ratio[x] = r; parent[x] = root
    return root
used = 0; used_nz = 0; changed = True; rounds = 0
while changed:
    changed = False; rounds += 1
    for r in rows:
        groups = {}
        for j, v in r:
            root = find2(j); q = ratio[j] if parent[j] != j else 1
            if dead[root]: continue
            groups[root] = (groups.get(root, 0) + v * q) % P_
        groups = {g: a for g, a in groups.items() if a}
        if len(groups) == 1:
            g = next(iter(groups)); dead[g] = True; changed = True; used += 1; used_nz += len(r)
        elif len(groups) == 2:
            (g1, a1), (g2, a2) = groups.items()
            parent[g2] = g1; ratio[g2] = (-a1) * pow(a2, P_ - 2, P_) % P_; changed = True; used += 1; used_nz += len(r)
roots = {find2(u) for u in range(n)}; free = [g for g in roots if not dead[g]]
res = {"prime": P_, "zero_weight_states": n, "equations": len(rows), "equation_nonzeros": sum(len(r) for r in rows),
       "rounds": rounds, "elimination_steps_used": used, "used_equation_nonzeros": used_nz, "free_root_groups_over_Fp": len(free),
       "conclusion": "dim over F_p <= 1, hence dim over Q(i,sqrt2) and C <= 1" if len(free) <= 1 else "INCONCLUSIVE"}
print(res, flush=True)
res["generators"] = "8 star planes (i,8) + 3 colour (Lean planeK set)"
json.dump(res, open(os.path.join(here, "uniqueness_star_planes_fp_result.json"), "w"), indent=1)
