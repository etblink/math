"""Exact exploration (Python, bounded): invariant-level Wishart Stein-Haff recursion.

For G = sum_r x_r x_r^T with nine rows of covariance A/2 (A = K^-1), the Lean
`gram_recursion` gives E[G_ac f] = 9/2 A_ac E f + 1/2 sum_b A_ab E[((D+D^T)G)_bc].
For phi = phi(s,u,v) of the invariants s = tr G, u = e2(G), v = det G, and
M_k(phi) = E[phi G^k], this specializes to the matrix identity (k >= 0)

  M_{k+1}(phi) = 1/2 A [ (9+k) M_k(phi) + sum_{j<k} M_{k-1-j}(p_{j+1} phi)
                         + 2 ( M_k(phi_s + s phi_u + u phi_v)
                               - M_{k+1}(phi_u + s phi_v) + M_{k+2}(phi_v) ) ]

with p_m = tr G^m and Cayley-Hamilton G^3 = sG^2 - uG + vI inside expectations.
Every M_k is alpha I + beta A + gamma A^2 with alpha, beta, gamma in Q[e1,e2,e3](A).

The script computes E[s^i u^l v^n G^p], p = 0,1,2, Gram weight <= 11, by this
recursion alone, and compares with `covmoment` of the pinned determinant-MGF audit
(blob 33ad0c17), whose functions are executed from the pinned source text up to
its input loading. Two negative controls must fail.
The script also replays the whole audit, with the reconstruction read from the
committed November 28 archive, to record which requests the trial actually uses.
Usage: python3 -I explore_haff_invariant_recursion.py [OUT_JSON]
"""
import hashlib, json, shutil, sys, tempfile, zipfile
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

D = Path(__file__).resolve().parent
AUDIT_BLOB = "33ad0c17c119cc5ff61d15b29ff503a47da35541"
CAP = 11


def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


# ---- polynomials in (e1,e2,e3) as dicts; triples (alpha, beta, gamma) ----
def padd(*terms):
    out = {}
    for c, p in terms:
        for k, v in p.items():
            out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}


def pmul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            k = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
            out[k] = out.get(k, 0) + x * y
    return {k: v for k, v in out.items() if v}


ONE = {(0, 0, 0): F(1)}
E1, E2, E3 = {(1, 0, 0): F(1)}, {(0, 1, 0): F(1)}, {(0, 0, 1): F(1)}
ZT = ({}, {}, {})


def tadd(*terms):
    return tuple(padd(*[(c, t[i]) for c, t in terms]) for i in range(3))


def tA(t):  # A (alpha I + beta A + gamma A^2), A^3 = e1 A^2 - e2 A + e3 I
    a, b, g = t
    return (pmul(E3, g), padd((1, a), (-1, pmul(E2, g))), padd((1, b), (1, pmul(E1, g))))


def ttr(t):
    a, b, g = t
    return padd((3, a), (1, pmul(E1, b)), (1, pmul(padd((1, pmul(E1, E1)), (-2, E2)), g)))


def scal(p):
    return (p, {}, {})


def make(nine=9, trace_terms=True):
    """Return M(i,l,n,k) = E[s^i u^l v^n G^k] as a triple, for k >= 0."""

    def w(i, l, n):
        return i + 2 * l + 3 * n

    @lru_cache(maxsize=None)
    def M(i, l, n, k):
        if min(i, l, n) < 0:
            return ZT
        if k >= 3:  # Cayley-Hamilton inside the expectation
            return tadd((1, M(i + 1, l, n, k - 1)), (-1, M(i, l + 1, n, k - 2)), (1, M(i, l, n + 1, k - 3)))
        if k == 0:
            return scal(E(i, l, n))
        return stein(i, l, n, k - 1)

    @lru_cache(maxsize=None)
    def stein(i, l, n, k):  # M_{k+1}(phi) from strictly lower Gram weight
        # p_1 = s, p_2 = s^2 - 2u, p_3 = s^3 - 3su + 3v, as monomial lists
        P = {1: [(1, (1, 0, 0))], 2: [(1, (2, 0, 0)), (-2, (0, 1, 0))],
             3: [(1, (3, 0, 0)), (-3, (1, 1, 0)), (3, (0, 0, 1))]}
        acc = [((nine + k), M(i, l, n, k))]
        if trace_terms:
            for j in range(k):
                for c, (a, b, d) in P[j + 1]:
                    acc.append((c, M(i + a, l + b, n + d, k - 1 - j)))
        # 2 E[grad phi G^{k+1}], phi = s^i u^l v^n
        ds = (i, (i - 1, l, n))
        du = (l, (i, l - 1, n))
        dv = (n, (i, l, n - 1))

        def sh(m, a, b, d):
            return (m[0] + a, m[1] + b, m[2] + d)

        grad = []
        # M_{k+1}(phi_s + s phi_u + u phi_v)
        for c, m in [(ds[0], ds[1]), (du[0], sh(du[1], 1, 0, 0)), (dv[0], sh(dv[1], 0, 1, 0))]:
            if c:
                grad.append((2 * c, M(*m, k + 1)))
        # - M_{k+2}(phi_u + s phi_v)
        for c, m in [(du[0], du[1]), (dv[0], sh(dv[1], 1, 0, 0))]:
            if c:
                grad.append((-2 * c, M(*m, k + 2)))
        # + M_{k+3}(phi_v)
        if dv[0]:
            grad.append((2 * dv[0], M(*dv[1], k + 3)))
        t = tadd(*acc, *grad)
        return tadd((F(1, 2), tA(t)))

    @lru_cache(maxsize=None)
    def E(i, l, n):
        if (i, l, n) == (0, 0, 0):
            return ONE
        if i > 0:
            return ttr(M(i - 1, l, n, 1))
        if l > 0:  # u = (s^2 - tr G^2)/2
            return padd((F(1, 2), ttr(M(1, l - 1, n, 1))), (F(-1, 2), ttr(M(0, l - 1, n, 2))))
        # v I = G^3 - s G^2 + u G, with G^3 from Stein (not Cayley-Hamilton)
        t = tadd((1, stein(0, 0, n - 1, 2)), (-1, M(1, 0, n - 1, 2)), (1, M(0, 1, n - 1, 1)))
        assert not t[1] and not t[2], "E[v phi] not scalar"
        return t[0]

    return M


def audit_covmoment():
    src = (D / "audit_mgf_integral.py").read_bytes()
    assert blob(src) == AUDIT_BLOB, blob(src)
    text = src.decode()
    prefix = text[: text.index("manifest=load(")]
    ns = {"__file__": str(D / "audit_mgf_integral.py"), "__name__": "audit_prefix"}
    exec(compile(prefix, "audit_mgf_integral.py[prefix]", "exec"), ns)
    return ns["covmoment"]


ARCHIVE = D.parent.parent / "original-archives" / "BFSS_fixed52_complete_computational_certificate_2026-11-28.zip"
ARCHIVE_SHA256 = "049469a0b3fe72849708a001906412efdc8ed965958e4f2302804408eecf2608"


def used_requests():
    """Replay the full audit in a scratch layout, recording covmoment arguments."""
    data = ARCHIVE.read_bytes()
    assert hashlib.sha256(data).hexdigest() == ARCHIVE_SHA256
    text = (D / "audit_mgf_integral.py").read_bytes().decode()
    cut = text.index("manifest=load(")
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
        seen, inner = set(), ns["covmoment"]

        def recording(e, p):
            seen.add((tuple(e), p))
            return inner(e, p)

        recording.cache_info = inner.cache_info
        ns["covmoment"] = recording
        import contextlib, io
        with contextlib.redirect_stdout(io.StringIO()):
            exec(compile(text[cut:], "audit[suffix]", "exec"), ns)
    return seen


def to_audit_keys(t, p):
    """alpha + beta*lambda0 + gamma*lambda0^2 in the audit's (a,b,c,j) keys."""
    out = {}
    for j in range(3):
        for (a, b, c), v in t[j].items():
            out[(a, b, c, j)] = out.get((a, b, c, j), 0) + v
    return {k: v for k, v in out.items() if v}


def requests():
    for p in range(3):
        for n in range(CAP // 3 + 1):
            for l in range(CAP // 2 + 1):
                for i in range(CAP + 1):
                    if i + 2 * l + 3 * n + p <= CAP:
                        yield (i, l, n), p


def compare(M, cov):
    """Number of mismatching requests; a request whose recursion is internally
    inconsistent (E[v phi] not a multiple of I) counts as a mismatch."""
    bad = 0
    for e, p in requests():
        try:
            mine = to_audit_keys(M(*e, p), p)
        except AssertionError:
            bad += 1
            continue
        ref = {k: v for k, v in cov(e, p).items() if v}
        bad += mine != ref
    return bad


def main():
    cov = audit_covmoment()
    reqs = list(requests())
    M = make()
    bad = compare(M, cov)
    print("genuine recursion mismatches:", bad, flush=True)
    # sanity: E[G] = 9/2 A, E[s] = 9/2 e1
    assert M(0, 0, 0, 1) == ({}, {(0, 0, 0): F(9, 2)}, {})
    ctrl = {"rows_8": compare(make(nine=8), cov), "drop_trace_terms": compare(make(trace_terms=False), cov)}
    used = used_requests()
    assert used <= set(reqs), "audit uses a request outside the weight-11 range"
    terms = sum(len(M(*e, p)[j]) for e, p in reqs for j in range(3))
    rec = {
        "schema": "fixed52-haff-invariant-exploration-v1",
        "evidence_type": "exact computation (C), bounded exploration; not Lean",
        "audit_blob": AUDIT_BLOB,
        "script_blob": blob(Path(__file__).read_bytes()),
        "gram_weight_cap": CAP,
        "requests_weight_le_11": len(reqs),
        "requests_used_by_trial": len(used),
        "used_by_p": {p: sum(1 for _, q in used if q == p) for p in range(3)},
        "mismatches": bad,
        "coefficient_terms_total": terms,
        "negative_controls_mismatches": ctrl,
    }
    print(json.dumps(rec, indent=1))
    assert len(reqs) == 203 and len(used) == 155 and bad == 0 and all(v > 0 for v in ctrl.values())
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(rec, indent=1) + "\n")


if __name__ == "__main__":
    main()
