"""Exact cross-check (Python, bounded) of the O8 + O9 chain through Lean-proved formulas only.

For every call moment(w1, w2, e, p, kind) that the pinned determinant-MGF audit makes while
assembling the trial's margin, recompute the value from:
  * the power-sum moment table (values of explore_haff_power_sum_relations.make, the same
    data kernel-checked in BFSSFixed52MomentTable), converted to the audit's (s, u, v)
    basis by s = p1, u = (p1^2 - p2)/2, v = (p1^3 - 3 p1 p2 + 2 p3)/6;
  * the inverse invariants of BFSSFixed52PairInverse: at K = gamma I - h u u^T - k v v^T,
    (tr, e2, det)(K^-1) = (gamma(2 gamma - h - k) + Delta, 3 gamma - h - k, 1) / (gamma Delta),
    and the contractions uu1, uu2, vv1, vv2, uv1, uv2 (u is the h-axis, v the k-axis);
  * the integrand family t^(2r) / (Delta^(4+L) sqrt Delta) / gamma^q of sphere_rational_replay
    and the Lean definition of rationalOrientation, replicated term for term.
The audit's own moment() values (recorded by replaying the audit from the committed archive)
must agree exactly. A negative control perturbs one contraction formula.
Usage: python3 -I explore_o9_orientation_chain.py [OUT_JSON]
"""
import contextlib, hashlib, io, json, shutil, sys, tempfile, zipfile
from fractions import Fraction as F
from math import comb
from pathlib import Path

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D))
from explore_haff_power_sum_relations import make, suv_to_psum  # noqa: E402
from explore_haff_invariant_recursion import blob, tadd, ARCHIVE, ARCHIVE_SHA256  # noqa: E402


def audit_moment_calls():
    """Replay the audit; return widths and {(w1,w2,e,p,kind): value} for every moment() call."""
    data = ARCHIVE.read_bytes()
    assert hashlib.sha256(data).hexdigest() == ARCHIVE_SHA256
    text = (D / "audit_mgf_integral.py").read_bytes().decode()
    cut = text.index("manifest=load(")
    calls = {}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "local-exact").mkdir()
        shutil.copy(D.parent / "LITERAL_FIXED52_TRIAL_001.json", tmp)
        shutil.copy(D / "reconstructed_grouped_integral.json", tmp / "local-exact")
        with zipfile.ZipFile(ARCHIVE) as z:
            (tmp / "local-exact" / "reconstruction_13fit_2hold.json").write_bytes(
                z.read("replay/reconstruction_13fit_2hold.json"))
        ns = {"__file__": str(D / "audit_mgf_integral.py"), "__name__": "audit_full"}
        exec(compile(text[:cut], "audit[prefix]", "exec"), ns)
        ns["D"] = tmp / "local-exact"
        inner = ns["moment"]

        def recording(w1, w2, e, p, kind):
            v = inner(w1, w2, e, p, kind)
            calls[(w1, w2, tuple(e), p, kind)] = v
            return v

        recording.cache_info = inner.cache_info
        ns["moment"] = recording
        with contextlib.redirect_stdout(io.StringIO()):
            exec(compile(text[cut:], "audit[suffix]", "exec"), ns)
        widths = ns["widths"]
    return widths, calls


def rational_orientation(a, b, c, r, L, q):
    """Term-for-term replica of the Lean `rationalOrientation`."""
    g, h, k = (a + c) / 2, (a - b) / 2, (c - b) / 2
    d = (g - h) * (g - k)
    n = 3 + L - r
    assert n >= 0
    s = sum(F(comb(n, j)) * (h * k) ** j / ((2 * (r + j) + 1) * (g * b) ** (r + j)) for j in range(n + 1))
    return s / (g ** (5 + q) * d ** (n + 1))


def zpoly_mul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            out[a + b] = out.get(a + b, 0) + x * y
    return out


def zpow(p, n):
    out = {0: F(1)}
    for _ in range(n):
        out = zpoly_mul(out, p)
    return out


def contraction(kind, j, g, h, k):
    """(numerator polynomial in z = t^2, extra Delta power) of the j-th basis matrix I, K^-1, K^-2."""
    Dz = {0: (g - h) * (g - k), 1: -h * k}
    k1, k2 = 3 * g - h - k, 2 * g - h - k
    if kind == "scalar":
        assert j == 0
        return {0: F(1)}, 0
    if kind == "I":  # tr I, tr K^-1 = e1, tr K^-2 = e1^2 - 2 e2
        if j == 0:
            return {0: F(3)}, 0
        e1n = {0: Dz[0] / g + k2, 1: Dz[1] / g}  # numerator of e1 over Delta
        if j == 1:
            return e1n, 1
        sq = zpoly_mul(e1n, e1n)
        return {r: sq.get(r, 0) - 2 * k1 / g * Dz.get(r, 0) for r in set(sq) | set(Dz)}, 2
    if kind in ("n", "m"):  # u^T K^-j u (h-axis: coefficient k) / v^T K^-j v (coefficient h)
        c0 = k if kind == "n" else h
        return [({0: F(1)}, 0), ({0: g - c0, 1: c0}, 1), ({0: (g - c0) ** 2, 1: c0 * (2 * g - c0)}, 2)][j]
    if kind == "cross":  # t * u^T K^-j v
        return [({1: F(1)}, 0), ({1: g}, 1), ({1: g * g - h * k, 2: h * k}, 2)][j]
    raise ValueError(kind)


def J(widths, w1, w2, triple, kind, perturb=False):
    a, b = widths[w1]
    c, d = widths[w2]
    assert b == d
    g, h, k = (a + c) / 2, (a - b) / 2, (c - b) / 2
    Dz = {0: (g - h) * (g - k), 1: -h * k}
    k1, k2 = 3 * g - h - k, 2 * g - h - k
    total = F(0)
    for j in range(3):
        if not triple[j]:
            continue
        num, dp = contraction(kind, j, g, h, k)
        if perturb and kind == "n" and j == 1:
            num = {0: g - k, 1: 2 * k}
        for (x, y, w), coef in triple[j].items():
            # e1^x e2^y e3^w at K^-1 = (Delta + g k2)^x k1^y / (g Delta)^(x+y+w)
            P = zpoly_mul(zpow({0: Dz[0] + g * k2, 1: Dz[1]}, x), num)
            L, q = x + y + w + dp, x + y + w
            for r, cr in P.items():
                if cr:
                    total += coef * k1 ** y * cr * rational_orientation(a, b, c, r, L, q)
    return total


def value(widths, M, w1, w2, e, p, kind, perturb=False):
    a, b = widths[w1]
    c, _ = widths[w2]
    h, k = (a - b) / 2, (c - b) / 2
    triple = tadd(*[(x, M(p, *w)) for w, x in suv_to_psum(*e).items()])
    Jk = lambda kd: J(widths, w1, w2, triple, kd, perturb)
    if kind == "scalar":
        return Jk("scalar")
    if kind == "I":
        return Jk("I")
    if kind == "A":
        return a * Jk("I") - 2 * h * Jk("n")
    if kind == "B":
        return c * Jk("I") - 2 * k * Jk("m")
    if kind == "BA":
        return a * c * Jk("I") - 2 * h * c * Jk("n") - 2 * k * a * Jk("m") + 4 * h * k * Jk("cross")
    raise ValueError(kind)


def main():
    widths, calls = audit_moment_calls()
    M = make()
    bad = sum(value(widths, M, *key) != v for key, v in calls.items())
    ctrl = sum(value(widths, M, *key, perturb=True) != v for key, v in calls.items())
    kinds = {}
    for key in calls:
        kinds[key[4]] = kinds.get(key[4], 0) + 1
    rec = {
        "schema": "fixed52-o9-orientation-chain-v1",
        "evidence_type": "exact computation (C) through Lean-proved formulas; not Lean",
        "script_blob": blob(Path(__file__).read_bytes()),
        "helpers": {n: blob((D / n).read_bytes()) for n in
                    ("explore_haff_power_sum_relations.py", "explore_haff_invariant_recursion.py")},
        "audit_moment_calls": len(calls),
        "by_kind": dict(sorted(kinds.items())),
        "width_pairs": sorted({f"{k[0]},{k[1]}" for k in calls}),
        "mismatches": bad,
        "negative_control_uu1_perturbed_mismatches": ctrl,
    }
    print(json.dumps(rec, indent=1))
    assert bad == 0 and ctrl > 0
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(rec, indent=1) + "\n")


if __name__ == "__main__":
    main()
