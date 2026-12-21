"""(1) Spin(6)-vector sector dimensions: SU(4) irrep 6 (x) det^k = S_(k+1,k+1,k,k)C^4 pairs with
S_(4^k,2)C^6 in Lambda(C^4 (x) C^6) (skew Howe duality); the derivative directions j >= 3 (K_{a,j},
Delta n = +-2, Spin(6) vector) map Spin(6)-singlets into these. (2) Cycle structure of the union of
the native Majorana pairing (b, b^1) and the adapted pairing b -> pi_J(b), J = g0 g1 g2: each
alternating cycle of length 2L gives an L-mode block of the native<->adapted Fock intertwiner.
(3) Native-vacuum coefficient of the seed."""
import sys, json, numpy as np
sys.path.insert(0, sys.argv[1]); from ops import perm, sign, load_seed
def schur_dim(lam, n):
    lam = list(lam) + [0] * (n - len(lam)); num = den = 1
    for i in range(n):
        for j in range(i + 1, n): num *= (lam[i] - lam[j] + j - i); den *= (j - i)
    return num // den
vec = {4 * k + 2: schur_dim([4] * k + [2], 6) for k in range(6)}
G = []
for i in range(3):
    g = np.zeros((16, 16), dtype=np.int64)
    for b in range(16): g[b, perm[i][b]] = sign[i][b]
    G.append(g)
Jm = G[0] @ G[1] @ G[2]; piJ = [int(np.nonzero(Jm[b])[0][0]) for b in range(16)]
seen, cycles = set(), []
for b0 in range(16):
    if b0 in seen: continue
    cyc, b, step = [], b0, 0
    while True:
        cyc.append(b); seen.add(b)
        b = (b ^ 1) if step % 2 == 0 else piJ[b]; step += 1
        if b == b0 and step % 2 == 0: break
    cycles.append(cyc)
seed = load_seed(sys.argv[2])
res = {"spin6_vector_multiplicity_space_dims_by_n": vec, "spin6_vector_total": sum(vec.values()),
       "adapted_pairing_piJ": piJ, "alternating_cycles": cycles, "cycle_lengths": [len(c) for c in cycles],
       "seed_native_vacuum_coefficient": seed.get(0), "seed_native_full_coefficient": seed.get((1 << 24) - 1)}
print(json.dumps(res, indent=1)); json.dump(res, open("binding_facts_result.json", "w"), indent=1)
