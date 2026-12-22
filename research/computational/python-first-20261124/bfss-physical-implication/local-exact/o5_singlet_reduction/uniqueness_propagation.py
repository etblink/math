"""Feasibility test for a representation-theory-free seed-uniqueness certificate (float, exploratory, C).
Unknowns: coefficients of an invariant vector on the adapted Fock basis states of zero weight for the rank-5 torus
(Spin(9) planes 01, 34, 56, 78 and colour). Equations: annihilation by every nonzero-weight component of the 36 so(9)
and 3 colour generators (an invariant vector is annihilated by the whole Lie algebra). Propagation: each unknown is
tracked as ratio * root (union-find) or forced zero; an equation whose surviving terms reduce to one root group forces it
to zero; to two groups, merges them. Success = exactly one free root group: then the solution space has dimension <= 1,
witnessed by a sparse ordered certificate (pivot equations). Reports certificate size."""
import os, sys, json, itertools, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
sys.argv = [sys.argv[0], '../o5_mass_native_check']
import fock_sim as fs
from howe_model import spin_gen, col_gen
gens = [fs.bilinear_terms(spin_gen(p, q)) for p in range(9) for q in range(p + 1, 9)] + [fs.bilinear_terms(col_gen(a)) for a in range(3)]
tor = [fs.bilinear_terms(spin_gen(0, 1)), fs.bilinear_terms(spin_gen(3, 4)), fs.bilinear_terms(spin_gen(5, 6)),
       fs.bilinear_terms(spin_gen(7, 8)), fs.bilinear_terms(col_gen(0))]
vac = (np.array([0], np.int64), np.array([1 + 0j]))
def eig_on(terms, m):
    st = (np.array([m], np.int64), np.array([1 + 0j])); out = fs.apply_terms(st, terms)
    if not len(out[0]): return 0j
    assert len(out[0]) == 1 and out[0][0] == m, "torus generator not diagonal on adapted basis"
    return out[1][0]
c0 = np.array([eig_on(H, 0) for H in tor]); w = np.array([[eig_on(H, 1 << P) for H in tor] for P in range(24)]) - c0
assert np.abs(w.real).max() < 1e-12 and np.abs(c0).max() < 1e-12, "torus eigenvalues must be i * weight"
w = w.imag; c0 = c0.imag                        # torus generators are i * weight
masks = np.arange(1 << 24, dtype=np.int64)
tot = np.tile(c0, (1, 1)).repeat(len(masks), 0) if False else None
W = np.zeros((len(masks), 5))
for P in range(24): W += np.outer(((masks >> P) & 1).astype(float), w[P])
W += c0
zero = masks[np.all(np.abs(W) < 1e-9, axis=1)]; del W
print("zero-weight states", len(zero), flush=True)
col = {int(m): n for n, m in enumerate(zero)}
# weight change of a term = weight of its output minus input: decompose each generator by weight change
def term_shift(ops):
    s = np.zeros(5)
    for dag, P in ops: s += w[P] if dag else -w[P]
    return tuple(np.round(s, 6))
comps = {}
for g in gens:
    for c, ops in g:
        sh = term_shift(ops)
        if all(abs(x) < 1e-9 for x in sh): continue
        comps.setdefault((id(g), sh), []).append((c, ops))
print("nonzero-weight generator components", len(comps), flush=True)
rows = []                                            # each row: list of (col index, coeff)
for (gid, sh), terms in comps.items():
    acc = {}
    for c, ops in terms:
        m, cc = fs.apply_ops(zero, np.ones(len(zero), complex), ops)
        src = zero[np.isin(zero, zero)]          # placeholder
        # recover source columns: apply_ops keeps order of kept inputs; recompute keep mask
        keep = np.ones(len(zero), bool); mm_ = zero.copy()
        for dag, P in reversed(ops):
            b = (mm_ >> P) & 1; keep &= (b == 0) if dag else (b == 1); mm_ = mm_ ^ (np.int64(1) << P)
        srcs = np.nonzero(keep)[0]
        for out_m, coef, sidx in zip(m, cc, srcs):
            acc.setdefault(int(out_m), {}); acc[int(out_m)][int(sidx)] = acc[int(out_m)].get(int(sidx), 0) + c * coef
    for out_m, d_ in acc.items():
        r = [(j, v) for j, v in d_.items() if abs(v) > 1e-12]
        if r: rows.append(r)
print("equations", len(rows), "total nonzeros", sum(len(r) for r in rows), flush=True)
n = len(zero); parent = list(range(n)); ratio = [1 + 0j] * n; dead = [False] * n
def find(u):
    if parent[u] == u: return u, 1 + 0j
    r, q = find(parent[u]); parent[u] = r; ratio[u] *= q; return r, ratio[u]
sys.setrecursionlimit(100000)
used = 0; changed = True; rounds = 0
while changed:
    changed = False; rounds += 1
    for r in rows:
        groups = {}
        for j, v in r:
            root, q = find(j)
            if dead[root]: continue
            groups[root] = groups.get(root, 0) + v * q
        groups = {g: a for g, a in groups.items() if abs(a) > 1e-9}
        if len(groups) == 1:
            g = next(iter(groups)); dead[g] = True; changed = True; used += 1
        elif len(groups) == 2:
            (g1, a1), (g2, a2) = groups.items()
            parent[g2] = g1; ratio[g2] = -a1 / a2; changed = True; used += 1
roots = {find(u)[0] for u in range(n)}; free = [g for g in roots if not dead[g]]
res = {"zero_weight_states": n, "equations": len(rows), "equation_nonzeros": sum(len(r) for r in rows),
       "propagation_rounds": rounds, "pivot_equations_used": used, "free_root_groups": len(free),
       "unknowns_forced_zero": sum(1 for u in range(n) if dead[find(u)[0]])}
print(res, flush=True)
json.dump(res, open(os.path.join(here, "uniqueness_propagation_result.json"), "w"), indent=1)
# ---- strict triangular peeling (raw unknowns): an equation is used only when exactly one of its unknowns is still
# undetermined; its coefficient there is the pivot. If every unknown is reached from one root, then on the solution
# space the root coefficient determines everything (if it is 0, all are 0 by induction): dim <= 1. No values needed.
from collections import deque
def peel(root):
    occ = [[] for _ in range(n)]
    for e, r in enumerate(rows):
        for j, v in r: occ[j].append(e)
    und = [len(r) for r in rows]; det = [False] * n; det[root] = True; order = [root]; piv = []
    q = deque(e for e in range(len(rows)) if und[e] == 1)          # single-unknown equations force zeros
    for e in occ[root]:
        und[e] -= 1
        if und[e] == 1: q.append(e)
    while q:
        e = q.popleft()
        if und[e] != 1: continue
        j, v = next((j, v) for j, v in rows[e] if not det[j])
        if abs(v) < 1e-9: continue
        det[j] = True; order.append(j); piv.append((e, j)); und[e] = 0
        for e2 in occ[j]:
            und[e2] -= 1
            if und[e2] == 1: q.append(e2)
    return sum(det), piv
best = None
for root in [col[0] if 0 in col else 0] + list(range(0, n, max(1, n // 40))):
    reached, piv = peel(root)
    if best is None or reached > best[1]: best = (root, reached, piv)
    if reached == n: break
root, reached, piv = best
res.update({"peel_root_mask": int(zero[root]), "peel_reached": reached, "peel_pivots": len(piv),
            "peel_certificate_nonzeros": sum(len(rows[e]) for e, _ in piv),
            "peel_min_abs_pivot": float(min(abs(dict(rows[e])[j]) for e, j in piv)) if piv else None})
print({k: res[k] for k in ("peel_root_mask", "peel_reached", "peel_pivots", "peel_certificate_nonzeros", "peel_min_abs_pivot")}, flush=True)
json.dump(res, open(os.path.join(here, "uniqueness_propagation_result.json"), "w"), indent=1)
