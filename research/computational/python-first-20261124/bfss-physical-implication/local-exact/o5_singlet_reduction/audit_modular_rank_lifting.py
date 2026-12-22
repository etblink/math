"""Independent audit controls for the two modular rank-lifting arguments (evidence C, exact mod p).

(1) Ring map: p prime (deterministic Miller-Rabin, bases <= 37 suffice below 3.3e24), p = 1 mod 8,
    i_p^2 = -1, r_p^2 = 2, so Z[i, sqrt2, 1/2] -> F_p is a ring homomorphism.
(2) Fock model faithfulness of exact_uniqueness_certificate.py: the mod-p Majorana expansion
    psi_x = sum_P b[P][x] a_P + bbar[P][x] a_P^dag satisfies the CAR {psi_x, psi_y} = c delta_xy with one
    c != 0 (48 x 48 exact check). Any CAR representation on the 2^24 Fock space is equivalent to the
    standard one (uniqueness of the irreducible Cl(48) module, A), so invariant dimensions agree.
(3) Lie homomorphism check (all 741 pairs, 3 random basis states each) with an independently written Fock application: for random generator
    pairs (X, Y) of the 36 so(9) + 3 colour generators (antisymmetrised) and random basis states,
    [G(X), G(Y)] e_m = kappa G([X, Y]) e_m with one global kappa.
Union-find soundness and the Hankel rank inequality are audited analytically in the memo."""
import os, sys, random, itertools, json, numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
src = open(os.path.join(here, "exact_uniqueness_certificate.py")).read()
ns = {"__file__": os.path.join(here, "exact_uniqueness_certificate.py")}
exec(compile(src[:src.index("def bil_form")], "euc_head", "exec"), ns)
P, I_P, R_P, b, bbar, spin_gen, col_gen = (ns[k] for k in ("P_", "I_P", "R_P", "b", "bbar", "spin_gen", "col_gen"))
def is_prime(n):
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
res = {"prime": P, "is_prime": is_prime(P), "p_mod_8": P % 8, "i_p_sq_is_minus1": I_P * I_P % P == P - 1,
       "r_p_sq_is_2": R_P * R_P % P == 2}
# (2) CAR
car = [[sum(b[q][x] * bbar[q][y] + bbar[q][x] * b[q][y] for q in range(24)) % P for y in range(48)] for x in range(48)]
c = car[0][0]
res["car_constant_nonzero"] = c != 0
res["car_exact"] = all(car[x][y] == (c if x == y else 0) for x in range(48) for y in range(48))
# (3) homomorphism, independent single-state Fock application
def bilinear_terms(A):
    nz = [(x, y, int(A[x, y]) % P) for x in range(48) for y in range(48) if int(A[x, y]) % P]
    T = {}
    for (d1, X1), (d2, X2) in itertools.product(((False, b), (True, bbar)), repeat=2):
        for p_ in range(24):
            for q_ in range(24):
                v = sum(X1[p_][x] * a * X2[q_][y] for x, y, a in nz) % P
                if v: T[(d1, p_, d2, q_)] = (T.get((d1, p_, d2, q_), 0) + v) % P
    return T
def op1(dag, mode, m):
    bit = (m >> mode) & 1
    if bit == dag: return None, 0
    sg = -1 if bin(m & ((1 << mode) - 1)).count("1") % 2 else 1
    return m ^ (1 << mode), sg
def apply(T, state):
    out = {}
    for m, a in state.items():
        for (d1, p_, d2, q_), v in T.items():
            m1, s1 = op1(d2, q_, m)
            if m1 is None: continue
            m2, s2 = op1(d1, p_, m1)
            if m2 is None: continue
            out[m2] = (out.get(m2, 0) + a * v * s1 * s2) % P
    return {k: v for k, v in out.items() if v}
def anti(A): return A - A.T
gens = [anti(spin_gen(p_, q_)) for p_ in range(9) for q_ in range(p_ + 1, 9)] + [anti(col_gen(a)) for a in range(3)]
terms = [bilinear_terms(A) for A in gens]
rng = random.Random(20261221); kappa = None; checks = 0; ok = True; nonzero = 0
pairs = [(i, j) for i in range(39) for j in range(i + 1, 39)]   # all 741 pairs
for i, j in pairs:
    C = gens[i].dot(gens[j]) - gens[j].dot(gens[i]); TC = bilinear_terms(C)
    for _ in range(3):
        m = rng.getrandbits(24); e = {m: 1}
        lhs = apply(terms[i], apply(terms[j], e)); r2 = apply(terms[j], apply(terms[i], e))
        for k, v in r2.items(): lhs[k] = (lhs.get(k, 0) - v) % P
        lhs = {k: v for k, v in lhs.items() if v}; rhs = apply(TC, e); checks += 1
        if not rhs and not lhs: continue
        if kappa is None and rhs:
            k0 = next(iter(rhs)); kappa = lhs.get(k0, 0) * pow(rhs[k0], P - 2, P) % P
        nonzero += 1
        if set(lhs) != set(rhs) or any(lhs[k] != kappa * rhs[k] % P for k in rhs): ok = False
res.update({"homomorphism_checks": checks, "homomorphism_nonzero_checks": nonzero,
            "kappa": kappa, "kappa_nonzero": bool(kappa), "homomorphism_all_ok": ok,
            "kappa_over_car_c": kappa * pow(c, P - 2, P) % P if kappa else None})
print(json.dumps(res, indent=1))
json.dump(res, open(os.path.join(here, "audit_modular_rank_lifting_result.json"), "w"), indent=1)
