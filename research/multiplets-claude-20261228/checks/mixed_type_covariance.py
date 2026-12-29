"""Exact checks of the finite and infinitesimal rotation laws of the mixed-type multiplier A_m.

Usage: python3 -I mixed_type_covariance.py PATH/SU2RealGammaProbe.lean

All arithmetic is exact: Python integers and Fractions, Gaussian rationals as pairs, dual numbers for derivatives. No floating point and no Fock vector.

Why 48 x 48 matrices suffice.  With K_a(x) = sum x_iA gamma^i_as theta^A_s = r N_a,

    A(x) = p(x) sum_ab M(x)_ab K_a K_b = sum q(x)_{(A,s),(B,t)} theta^A_s theta^B_t,   q^{AB} = p (x_A.gamma) M (x_B.gamma).

M is antisymmetric, so q is antisymmetric in the pair (A,s),(B,t); by CAR such a quadratic expression determines q and has no scalar part.  A fermion rotation E with
E theta_b E^-1 = sum_a s_ab theta_a sends q to (1 x s) q (1 x s)^T.  So the operator identities for A are equivalent to the identities for q tested here.

Source conventions (Lean): spatial S = exp t(E_i8 - E_8i); spin s = exp(t/2 gamma^i gamma^8); (U f)(x) = E f(S^T x); E theta_b E^-1 = sum_a s_ab theta_a;
J_ij = sum_A (x_i p_j - x_j p_i) - (i/4) theta gamma^i gamma^j theta, p = -i d.
"""
import argparse, hashlib, itertools, json, random, re
from fractions import Fraction as Fr
from pathlib import Path

BLOB = "b9b8192055c70f0d001d7982669b9823c55562ed"
R16, R9 = range(16), range(9)


def need(ok, label):
    if not ok:
        raise SystemExit("FAIL: " + label)


# ---------- scalars: Gaussian rationals with one dual direction: (re, im) + eps (re', im') ----------
class Z:
    __slots__ = ("a", "b", "c", "d")

    def __init__(s, a=0, b=0, c=0, d=0):
        s.a, s.b, s.c, s.d = a, b, c, d

    def __add__(s, o):
        o = z(o); return Z(s.a + o.a, s.b + o.b, s.c + o.c, s.d + o.d)
    __radd__ = __add__

    def __neg__(s):
        return Z(-s.a, -s.b, -s.c, -s.d)

    def __sub__(s, o):
        return s + (-z(o))

    def __mul__(s, o):
        o = z(o)
        return Z(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a,
                 s.a * o.c - s.b * o.d + s.c * o.a - s.d * o.b, s.a * o.d + s.b * o.c + s.c * o.b + s.d * o.a)
    __rmul__ = __mul__

    def __eq__(s, o):
        o = z(o); return (s.a, s.b, s.c, s.d) == (o.a, o.b, o.c, o.d)

    def zero(s):
        return not (s.a or s.b or s.c or s.d)

    def value(s):
        return Z(s.a, s.b)

    def slope(s):
        return Z(s.c, s.d)


def z(x):
    return x if isinstance(x, Z) else Z(x)


I = Z(0, 1)


# ---------- sparse matrices {(i, j): Z} ----------
def mul(A, B):
    rows = {}
    for (j, k), v in B.items():
        rows.setdefault(j, []).append((k, v))
    out = {}
    for (i, j), u in A.items():
        for k, v in rows.get(j, ()):
            out[i, k] = out[i, k] + u * v if (i, k) in out else u * v
    return {k: v for k, v in out.items() if not v.zero()}


def add(*terms):
    out = {}
    for c, A in terms:
        for k, v in A.items():
            out[k] = out[k] + c * v if k in out else c * v
    return {k: v for k, v in out.items() if not v.zero()}


def tr(A):
    return {(j, i): v for (i, j), v in A.items()}


def same(A, B):
    return not add((1, A), (-1, B))


ID = {(i, i): Z(1) for i in R16}


def gammas(path):
    raw = path.read_bytes()
    need(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == BLOB, "source blob")
    text = raw.decode()

    def table(name):
        block = text.split("private def " + name + " :", 1)[1].split("/--", 1)[0]
        return [[int(v) for v in re.findall(r"-?\d+", r)] for _, r in re.findall(r"\|\s*(\d)\s*=>\s*!\[([^\]]*)\]", block)]
    p, s = table("perm"), table("sign")
    return [{(a, p[k][a]): Z(s[k][a]) for a in R16} for k in R9]


# ---------- the multiplier ----------
def alt(a, b, c, norm=Fr(1, 6)):
    P = lambda *f: mul(mul(f[0], f[1]), f[2])
    return add((norm, P(a, b, c)), (norm, P(b, c, a)), (norm, P(c, a, b)), (-norm, P(b, a, c)), (-norm, P(a, c, b)), (-norm, P(c, b, a)))


def slash(G, v):
    return add(*[(v[k], G[k]) for k in R9])


def q(G, x, zz, w, m, triple=alt):
    """Colour blocks of A_m(x) r^2 as a quadratic form in theta. x[i][A]; result {(A, B): 16 x 16}."""
    zx = [sum((zz[k] * x[k][A] for k in R9), Z()) for A in range(3)]
    v = [sum((zx[A] * x[j][A] for A in range(3)), Z()) for j in R9]           # (z^T X)_j
    s = sum((a * a for a in zx), Z())                                         # z^T X z
    c = Z(1)
    for _ in range(m - 1):
        c = c * s
    M = triple(slash(G, v), slash(G, zz), slash(G, w))
    X = [slash(G, [x[i][A] for i in R9]) for A in range(3)]
    return {(A, B): add((c, mul(mul(X[A], M), X[B]))) for A in range(3) for B in range(3)}, add((c, M))


def eqb(p, r):
    return all(same(p[k], r[k]) for k in p)


def conj(p, s):
    t = tr(s)
    return {k: mul(mul(s, v), t) for k, v in p.items()}


def plane(G, i, j, h):
    """(S, s~, n): rational rotation by the angle 2 arctan h in the plane (i,j), S = exp t(E_ij - E_ji); s = s~/sqrt n, s~ = 1 + h g_i g_j, n = 1 + h^2."""
    n = 1 + h * h
    S = {(k, k): Fr(1) for k in R9}
    S[i, i] = S[j, j] = (1 - h * h) / n
    S[i, j], S[j, i] = 2 * h / n, -2 * h / n
    return S, add((1, ID), (h, mul(G[i], G[j]))), n


def act(S, v):
    return [sum((v[k] * S.get((l, k), 0) for k in R9), Z()) for l in R9]


def actT(S, x):
    return [[sum((x[l][A] * S.get((l, k), 0) for l in R9), Z()) for A in range(3)] for k in R9]


def compose(S, T):
    out = {}
    for (i, j), u in S.items():
        for (k, l), v in T.items():
            if j == k:
                out[i, l] = out.get((i, l), 0) + u * v
    return {k: v for k, v in out.items() if v}


def vec(**e):
    v = [Z() for _ in R9]
    for k, c in e.items():
        v[int(k[1:])] = z(c)
    return v


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("lean_source", type=Path)
    G = gammas(ap.parse_args().lean_source)
    rnd = random.Random(20261228)
    rep = {"python": "exact", "source_blob": BLOB}
    zz, w = vec(e8=1, e7=I), vec(e6=1, e5=I)
    pt = lambda: [[Z(rnd.randint(-3, 3)) for _ in range(3)] for _ in R9]

    # 0. source algebra
    for i, j in itertools.product(R9, repeat=2):
        need(same(add((1, mul(G[i], G[j])), (1, mul(G[j], G[i]))), add((2 if i == j else 0, ID))), "Clifford")
    need(all(same(tr(g), g) for g in G), "symmetric")
    # 1. s gamma_k s^-1 = sum_l S_lk gamma_l, all 36 planes and all k; the inverse convention fails
    h, good, bad = Fr(1, 3), 0, 0
    for i, j in itertools.combinations(R9, 2):
        S, s, n = plane(G, i, j, h)
        need(same(mul(s, tr(s)), add((n, ID))), "s orthogonal")
        for k in R9:
            lhs = mul(mul(s, G[k]), tr(s))
            need(same(lhs, add(*[(n * S.get((l, k), 0), G[l]) for l in R9])), "spin covers S")
            good += 1
            bad += k in (i, j) and not same(lhs, add(*[(n * S.get((k, l), 0), G[l]) for l in R9]))
    rep["gamma_intertwining"] = good
    need(bad == 72, "control: inverse S must fail on both plane axes"); rep["control_inverse_gamma"] = bad

    # 2. finite law  E A^{z,w}(S^T x) E^-1 = A^{Sz,Sw}(x), literal generator planes (i,8), other planes, and products
    ctl = dict(orbit_inverse=0, spin_inverse=0, polarization_not_rotated=0, polarization_inverse=0)
    finite = 0
    cases = [[(i, 8, Fr(1, 2))] for i in range(8)] + [[(8, 7, Fr(1))], [(6, 5, Fr(2))]] + \
            [[(rnd.randrange(8), 8, Fr(rnd.randint(1, 4), rnd.randint(1, 4))) for _ in range(3)] for _ in range(2)]
    # A quarter turn in the plane (8,7) multiplies z by a fourth root of unity, and A has degree 2m in z: it cannot see an inverse, nor (m even) an
    # unrotated polarization.  These passes are expected and listed; every other control must fail.
    blind = dict(polarization_not_rotated=0, polarization_inverse=0)
    todo = [(1, c) for c in cases] + [(2, c) for c in cases] + [(3, c) for c in cases[-3:]]
    for m, case in todo:
        if case == [(8, 7, Fr(1))]:
            blind["polarization_inverse"] += 1; blind["polarization_not_rotated"] += m % 2 == 0
        S, s, n = {(k, k): Fr(1) for k in R9}, ID, Fr(1)
        for (i, j, h) in case:
            S1, s1, n1 = plane(G, i, j, h); S, s, n = compose(S, S1), mul(s, s1), n * n1
        x = pt()
        rhs, _ = q(G, x, act(S, zz), act(S, w), m)
        rhs = {k: add((n, v)) for k, v in rhs.items()}
        need(eqb(conj(q(G, actT(S, x), zz, w, m)[0], s), rhs), "finite covariance"); finite += 1
        St = {(j, i): v for (i, j), v in S.items()}
        ctl["orbit_inverse"] += not eqb(conj(q(G, actT(St, x), zz, w, m)[0], s), rhs)
        ctl["spin_inverse"] += not eqb(conj(q(G, actT(S, x), zz, w, m)[0], tr(s)), rhs)
        r2 = {k: add((n, v)) for k, v in q(G, x, zz, w, m)[0].items()}
        ctl["polarization_not_rotated"] += not eqb(conj(q(G, actT(S, x), zz, w, m)[0], s), r2)
        r3 = {k: add((n, v)) for k, v in q(G, x, act(St, zz), act(St, w), m)[0].items()}
        ctl["polarization_inverse"] += not eqb(conj(q(G, actT(S, x), zz, w, m)[0], s), r3)
    rep["finite_covariance_cases"] = finite; rep["controls_finite_failing"] = ctl
    rep["controls_finite_blind_by_symmetry"] = blind
    need(all(v == finite - blind.get(k, 0) for k, v in ctl.items()), "a finite control passed: " + str(ctl))

    # 3. highest-weight equations.  [J_ij, A] = -i (x_i d_j - x_j d_i) A + (i/2)(q B - B q), B = gamma^i gamma^j, on every colour block
    # (from [J_ij, theta_a] = (i/2) sum_b B_ab theta_b and B antisymmetric; the donor is GeneratorRelations.bilin_commutator).
    def bracket(i, j, x, zz, w, m, triple=alt, spin=1):
        if i == j:
            return {(A, B): {} for A in range(3) for B in range(3)}
        y = [[Z() for _ in range(3)] for _ in R9]                             # d/de of x: direction x_i e_j - x_j e_i
        for A in range(3):
            y[j][A] = y[j][A] + x[i][A]; y[i][A] = y[i][A] - x[j][A]
        xe = [[Z(x[k][A].a, x[k][A].b, y[k][A].a, y[k][A].b) for A in range(3)] for k in R9]
        Q, _ = q(G, xe, zz, w, m, triple)
        B = mul(G[i], G[j]); hs = Fr(spin, 2) * I
        val = {k: {a: v.value() for a, v in M.items() if not v.value().zero()} for k, M in Q.items()}
        slo = {k: {a: v.slope() for a, v in M.items() if not v.slope().zero()} for k, M in Q.items()}
        return {k: add((-I, slo[k]), (hs, mul(val[k], B)), (-hs, mul(B, val[k]))) for k in Q}

    def equations(zz, w, m, x, triple=alt, spin=1, weights=None):
        l1, l2 = weights or (2 * m, 1)
        J = lambda i, j: bracket(i, j, x, zz, w, m, triple, spin)
        Q, _ = q(G, x, zz, w, m, triple)
        comb = lambda a, b: {k: add((1, a[k]), (I, b[k])) for k in a}
        isz = lambda p: all(not v for v in p.values())
        out = {"J87": eqb(J(8, 7), {k: add((l1, v)) for k, v in Q.items()}), "J65": eqb(J(6, 5), {k: add((l2, v)) for k, v in Q.items()})}
        out["J43"] = isz(J(4, 3)); out["J21"] = isz(J(2, 1))
        out["up1"] = all(isz(comb(J(8, k), J(7, k))) for k in range(7))
        out["up2"] = all(isz(comb(J(6, k), J(5, k))) for k in range(5))
        out["so5"] = all(isz(J(i, j)) for i, j in itertools.combinations(range(5), 2))
        out["nonzero"] = any(Q[k] for k in Q)
        return out
    for m in (1, 2, 3):
        for _ in range(2):
            e = equations(zz, w, m, pt()); need(all(e.values()), f"highest weight m={m}: {e}")
    rep["highest_weight"] = "all seven groups of equations, m=1,2,3, two integer points each"
    x = pt(); zc, wc = vec(e8=1, e7=-I), vec(e6=1, e5=-I)
    c = {"conjugate_z": equations(zc, w, 2, x), "conjugate_w": equations(zz, wc, 2, x), "spin_sign_reversed": equations(zz, w, 2, x, spin=-1),
         "w_not_orthogonal": equations(zz, vec(e6=1, e7=I), 2, x), "scalar_type_(5,0)": equations(zz, w, 2, x, weights=(5, 0)),
         "cyclic_sum_without_signs": equations(zz, w, 2, x, triple=lambda a, b, c: add((1, mul(mul(b, a), c)), (1, mul(mul(c, b), a))))}
    rep["controls_highest_weight"] = {k: [n for n, ok in e.items() if not ok] for k, e in c.items()}
    need(all(rep["controls_highest_weight"][k] for k in ("conjugate_z", "conjugate_w", "spin_sign_reversed", "w_not_orthogonal", "scalar_type_(5,0)")), "a highest-weight control passed")

    # 4. normalization: for z.z = z.w = 0 the 1/6 average differs from the plain product by symmetric traceless matrices only
    plain = lambda a, b, c: mul(mul(a, b), c)
    for m in (1, 2):
        x = pt(); Qa, Ma = q(G, x, zz, w, m); Qp, Mp = q(G, x, zz, w, m, plain); D = add((1, Mp), (-1, Ma))
        need(D and same(tr(D), D) and sum((v for (i, j), v in D.items() if i == j), Z()).zero(), "difference symmetric traceless")
        need(same(tr(Ma), add((-1, Ma))), "alternated triple antisymmetric")
        skew = lambda Q: {(A, B): add((Fr(1, 2), Q[A, B]), (Fr(-1, 2), tr(Q[B, A]))) for A, B in Q}
        need(eqb(skew(Qp), Qa), "plain product = 1/6 average as an operator")
        six = lambda a, b, c: alt(a, b, c, Fr(1))
        need(not eqb(q(G, x, zz, w, m, six)[0], Qa) and eqb(q(G, x, zz, w, m, six)[0], {k: add((6, v)) for k, v in Qa.items()}), "control: unnormalized sum is six times")
    rep["normalization"] = "1/6 average = ordered product gamma^(zX) gamma^z gamma^w modulo a zero operator; signed sum is 6 times (rejected)"

    # 5. {K_a, K_b} = r^2 delta: sum_A (x_A.gamma)^2 = r^2
    x = pt(); X = [slash(G, [x[i][A] for i in R9]) for A in range(3)]
    need(same(add(*[(1, mul(a, a)) for a in X]), add((sum((x[i][A] * x[i][A] for i in R9 for A in range(3)), Z()), ID))), "Clifford relation of K")
    rep["K_clifford"] = True

    # 6. quarter turns in the generator planes (i,8) and the covering of directions
    turns = [vec(e8=1, e7=I)] + [act(plane(G, i, 8, Fr(1))[0], zz) for i in range(7)]
    need(all(turns[i + 1][i] == 1 and turns[i + 1][7] == I and turns[i + 1][8] == 0 for i in range(7)), "quarter turn e8 -> e_i")
    need(act(plane(G, 7, 8, Fr(1))[0], zz) == [(-I) * c for c in zz], "plane (7,8) only multiplies z by -i")
    form = [sum((t[k].a ** 2 + t[k].b ** 2 for t in turns)) for k in R9]
    need(form == [1] * 7 + [8, 1], "sum of |z_s.n|^2 = 1 + 7 n_7^2"); rep["cover"] = "eight functions: sum_s |z_s.n|^2 = 1 + 7 n_7^2 >= 1"
    # inverse-convention trap: proper signed permutations R_s with R_s e8 = e_s whose transposes leave directions uncovered.
    back, covered = set(), set()
    for s in range(9):
        if s == 8:
            perm = {k: k for k in R9}
        else:
            src = 0 if s != 0 else 1
            perm = {8: s, src: 8}; perm.update(zip([k for k in R9 if k not in (8, src)], [k for k in R9 if k not in (8, s)]))
        sign = 1
        for a, b in itertools.combinations(R9, 2):
            sign *= 1 if perm[a] < perm[b] else -1
        R = {(perm[k], k): Fr(sign if k == 2 else 1) for k in R9}            # determinant +1
        need(compose(R, {(j, i): v for (i, j), v in R.items()}) == {(k, k): 1 for k in R9} and act(R, vec(e8=1)) == vec(**{f"e{s}": 1}), "R_s")
        zt = act({(j, i): v for (i, j), v in R.items()}, zz)                  # R_s^T z
        back |= {k for k in R9 if zt[k].a}; covered |= {k for k in R9 if not zt[k].zero()}
    need(back == {8, 0, 1} and 3 not in covered, "trap")
    rep["inverse_convention_cover"] = f"R_s e8 = e_s for all nine s, but R_s^T z has components only on the axes {sorted(covered)}: the sum vanishes at n = e3"
    print(json.dumps({"status": "PASS", **rep}, indent=1))


if __name__ == "__main__":
    main()
