"""Assemble the A+C discharge of O5 mass from the exact fit-fixture certificates (evidence C) and the Dec 18
polynomial-class argument (A). Checks, in exact rational arithmetic:
 (1) the certificates cover exactly the 13 Dec 18 fit fixtures, each with 256/256 exact equality, ratio 1,
     unperturbed seed and the pinned source blobs;
 (2) every frozen mass polynomial lies in the class sum s^a u^b v^c with a + 2b + 3c = D/2 (D even), and odd-D
     records are empty (zero polynomial);
 (3) for each even D occurring, the 13 x dim design matrix of the monomials at the fit fixtures has full column
     rank over Q (exact Fraction elimination; independent of the Dec 18 mod-prime minors, compared to them).
Conclusion recorded (A+C, not Lean): rowPair(l,r) = 1 * massPoly(l,r) for all sections, all X."""
import json, sys, os, itertools, hashlib
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); root = sys.argv[1]
FIT = ["123", "001", "012", "011", "111", "013", "112", "023", "113", "122", "134", "125", "114"]
dec18 = json.load(open(os.path.join(here, '..', '..', 'fixed52_global_reconstruction_rank_receipt_2026_12_18.json')))
assert dec18["fit"] == FIT and dec18["reconstruction_blob"] == "aef623abeed41d60c3c5ce1462c26a4582364964"
certs = {}; h3_zero_fixtures = []
for fx in FIT:
    c = json.load(open(os.path.join(here, 'mass_exact_certificates', f'mass_exact_{fx}.json')))["certificate"]
    assert c["equal"] == 256 and c["pairs"] == 256 and c["ratios"] == ["1"] and not c["seed_perturbed"], fx
    assert c["sources"]["reconstruction"] == "aef623abeed41d60c3c5ce1462c26a4582364964" and c["sources"]["seed"] == "91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0"
    assert c["sources"]["rows_lean"] == "1fb46099600dae2423c837e13acb8faed322f947"
    assert c["controls"]["flip_row1_sign_equal"] < 256
    if c["controls"]["h3_without_1_over_330_equal"] == 256:      # control insensitive only if every H3 Gram entry is 0
        cg = json.load(open(os.path.join(here, 'mass_exact_certificates', f'mass_exact_{fx}.json')))["core_gram"]
        assert all(v == "0" for k, v in cg.items() if "H3" in k), fx
        h3_zero_fixtures.append(fx)
    assert c["modulus_bits"] > c["gram_bound_bits"]
    certs[fx] = c
scripts = {json.dumps(c["scripts"], sort_keys=True) for c in certs.values()}
recp = f'{root}/replay/reconstruction_13fit_2hold.json'; raw = open(recp, 'rb').read()
assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == "aef623abeed41d60c3c5ce1462c26a4582364964"
recs = json.loads(raw)['records']['mass']
degs = {}
for R in recs:
    D = R.get('degree')
    if D is None:  # derive from the section keys (width, degree)
        a, b = (tuple(int(t) for t in z.split(',')) for z in R['pair']); D = a[1] + b[1]
    coeffs = R.get('coefficients', [])
    if D % 2: assert coeffs == [], ("odd degree record nonzero", R['pair'])
    for c in coeffs:
        assert c['G_power'] == 0; i, l, n = c['exponents']; assert i + 2*l + 3*n == D // 2, (R['pair'], D, c['exponents'])
    degs[D] = degs.get(D, 0) + 1
def monos(n): return [(a, b, c) for c in range(n // 3 + 1) for b in range((n - 3*c) // 2 + 1) for a in [n - 3*c - 2*b]]
def suv(fx):
    d = [int(t) for t in fx]; g = [x*x for x in d]
    return g[0]+g[1]+g[2], g[0]*g[1]+g[0]*g[2]+g[1]*g[2], g[0]*g[1]*g[2]
def rank(Mx):
    A = [[F(x) for x in row] for row in Mx]; r = 0
    for col in range(len(A[0])):
        p = next((k for k in range(r, len(A)) if A[k][col] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for k in range(len(A)):
            if k != r and A[k][col] != 0:
                f = A[k][col] / A[r][col]; A[k] = [x - f*y for x, y in zip(A[k], A[r])]
        r += 1
    return r
design = {}
for D in sorted(degs):
    if D % 2: continue
    n = D // 2; cols = monos(n); Mx = [[s**a * u**b * v**c for (a, b, c) in cols] for s, u, v in map(suv, FIT)]
    rk = rank(Mx); design[D] = {"dimension": len(cols), "rank_over_Q": rk, "full": rk == len(cols)}
    d18 = next((x for x in dec18["designs"] if x["kind"] == f"{D}:scalar"), None)
    design[D]["dec18_dimension"] = d18["dimension"] if d18 else None
    assert rk == len(cols) and (d18 is None or d18["dimension"] == len(cols)), D
out = {"scope": "A+C discharge of O5 mass at originalFixed52Seed: exact native fit-fixture values + polynomial class + full-rank designs + covariance (A). Not a Lean qualification.",
       "fit_fixtures": FIT, "certificates": {fx: {k: certs[fx][k] for k in ("modulus_bits", "gram_bound_bits", "primes", "seconds", "controls")} for fx in FIT},
       "mass_record_degree_counts": {str(k): v for k, v in sorted(degs.items())}, "designs_exact_rank": {str(k): v for k, v in design.items()},
       "script_blobs": sorted(scripts), "h3_cores_zero_at": h3_zero_fixtures, "conclusion": "For every pair of mass sections (l, r) and every X: rowPair(l,r)(X) = 1 * massPoly(l,r)(X)."}
json.dump(out, open(os.path.join(here, 'mass_uniqueness_assembly_result.json'), 'w'), indent=1)
print(json.dumps({"degrees": out["mass_record_degree_counts"], "designs": out["designs_exact_rank"]}, indent=1))
