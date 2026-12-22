"""Union-by-size elimination of the native FIXED52 uniqueness system over F_p, recording a UNION-FIND certificate
(evidence C, exact mod p).

Certificate format (checked step by step by an independent Python checker here and by the Lean checker
NativeUFChecker.lean): a list of steps, each = (row, inv, flip).
  State: per unknown j either root, dead, or link(parent, ratio) meaning c_j = ratio * c_parent.
  find(j): follow links (union by size keeps depth <= log2 n), multiplying ratios.
  Step: group the row's terms by live root (dead roots dropped), coefficients A_g = sum a_j * ratio_j.
    one nonzero group g:   require A_g * inv = 1; set g dead          (A_g c_g = 0  =>  c_g = 0)
    two nonzero groups:    (g1, A1), (g2, A2) in order of first appearance; flip = 0 links g2 -> g1 with
                           ratio -A1*inv where A2*inv = 1; flip = 1 links g1 -> g2 with ratio -A2*inv, A1*inv = 1.
  Final: every unknown resolves to the single live root R or to a dead root.
Conclusion: every F_p solution of the used rows satisfies c_j = rho_j c_R (rho_j = 0 when dead).
Also checks the qualified seed (native coordinates, Gaussian integers) against the resulting line mod p.
Usage: native_elimination.py SYSTEM_PKL OUT_DIR"""
import os, sys, json, time, pickle, hashlib
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, '..', 'o5_mass_native_check'))
from ops import load_seed
S = pickle.load(open(sys.argv[1], 'rb')); OUT = sys.argv[2]; os.makedirs(OUT, exist_ok=True)
P, IP, Z, rows = S['P'], S['I_P'], S['Z'], S['rows_p']; n = len(Z)
inv = lambda a: pow(a, P - 2, P)
t0 = time.time()
parent = list(range(n)); ratio = [1] * n; dead = [False] * n; size = [1] * n
def find(j):
    r = 1
    while parent[j] != j: r = r * ratio[j] % P; j = parent[j]
    return j, r
steps = []; changed = True; rounds = 0; used = set(); maxdepth = 0
while changed:
    changed = False; rounds += 1
    for ri, row in enumerate(rows):
        if ri in used: continue
        order = []; A = {}
        for j, a in row:
            g, r = find(j)
            if dead[g]: continue
            if g not in A: A[g] = 0; order.append(g)
            A[g] = (A[g] + a * r) % P
        live = [g for g in order if A[g]]
        if len(live) == 1:
            g = live[0]; steps.append((ri, inv(A[g]), 0)); dead[g] = True; used.add(ri); changed = True
        elif len(live) == 2:
            g1, g2 = live
            if size[g1] >= size[g2]:
                iv = inv(A[g2]); parent[g2] = g1; ratio[g2] = (-A[g1]) * iv % P; size[g1] += size[g2]; flip = 0
            else:
                iv = inv(A[g1]); parent[g1] = g2; ratio[g1] = (-A[g2]) * iv % P; size[g2] += size[g1]; flip = 1
            steps.append((ri, iv, flip)); used.add(ri); changed = True
def depth(j):
    d = 0
    while parent[j] != j: j = parent[j]; d += 1
    return d
maxdepth = max(depth(j) for j in range(n))
roots = sorted({find(j)[0] for j in range(n)}); live_roots = [g for g in roots if not dead[g]]
elim_s = round(time.time() - t0)
# independent re-check of the certificate from scratch (same semantics as the Lean checker)
def recheck():
    par = {}; rat = {}; dd = set()
    def fd(j):
        r = 1; k = 0
        while j in par:
            r = r * rat[j] % P; j = par[j]; k += 1
            assert k <= 64
        return j, r
    for ri, iv, flip in steps:
        order = []; A = {}
        for j, a in rows[ri]:
            g, r = fd(j)
            if g in dd: continue
            if g not in A: A[g] = 0; order.append(g)
            A[g] = (A[g] + a * r) % P
        live = [g for g in order if A[g]]
        if len(live) == 1:
            if A[live[0]] * iv % P != 1: return False
            dd.add(live[0])
        elif len(live) == 2:
            g1, g2 = live
            if flip == 0:
                if A[g2] * iv % P != 1: return False
                par[g2] = g1; rat[g2] = (-A[g1]) * iv % P
            else:
                if A[g1] * iv % P != 1: return False
                par[g1] = g2; rat[g1] = (-A[g2]) * iv % P
        else: return False
    fin = [fd(j) for j in range(n)]
    lr = {g for g, _ in fin if g not in dd}
    return len(lr) == 1, fin, lr, dd
ok, fin, lr, dd = recheck()
R = next(iter(lr)); rho = [0 if g in dd else r for g, r in fin]
# seed versus the line, mod p
seed = load_seed(os.path.join(here, '..', '..', '..', 'bfss-seed-transport', 'source_seed_integer.npz'))
sv = [((seed.get(int(Z[j]), (0, 0))[0] + seed.get(int(Z[j]), (0, 0))[1] * IP) % P) for j in range(n)]
seed_on_line = all(sv[j] == rho[j] * sv[R] % P for j in range(n)) and sv[R] != 0
used_rows = [r for r, _, _ in steps]
summary = {'unknowns': n, 'equations_available': len(rows), 'steps': len(steps), 'rounds': rounds,
           'kill_steps': sum(1 for s in steps if len(set()) == 0 and False) or None,
           'used_row_terms': sum(len(rows[r]) for r in used_rows), 'max_union_depth': maxdepth,
           'live_roots': len(live_roots), 'independent_recheck_ok': ok, 'line_root_index': R,
           'seed_coordinates_on_line_mod_p': seed_on_line, 'seed_root_coordinate_nonzero': sv[R] != 0,
           'dead_unknowns': sum(1 for x in rho if x == 0), 'elimination_seconds': elim_s, 'total_seconds': round(time.time() - t0)}
kills = 0
for ri, iv, flip in steps: pass
cert = {'P': P, 'n': n, 'root': R, 'rows': [rows[r] for r in used_rows], 'steps': [[iv, flip] for _, iv, flip in steps],
        'row_keys': [list(map(str, S['keys'][r])) for r in used_rows]}
raw = json.dumps(cert).encode(); open(os.path.join(OUT, 'native_uf_certificate.json'), 'wb').write(raw)
summary['certificate_sha256'] = hashlib.sha256(raw).hexdigest(); summary['certificate_bytes'] = len(raw)
json.dump(summary, open(os.path.join(here, 'native_elimination_summary' + os.environ.get('TAG', '') + '.json'), 'w'), indent=1)
print(json.dumps(summary, indent=1))
