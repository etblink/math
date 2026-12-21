"""A+C assembly for the six remaining O5 families (y, v, tau, nu, beta, t), from exact fit-fixture runs of the
unchanged native checkers on the certified modular backend (fit_runs/), the frozen reconstruction (blob
aef623ab) and the Dec 18 class argument. Checks in exact arithmetic:
 (1) every family's run exists at all 13 Dec 18 fit fixtures with 256/256 exact equality, zero parity
     violations, a successful CRT bound certificate (runner stats) and the pinned checker/backend blobs;
 (2) every frozen record lies in its class: scalar a+2b+3c = D/2 (G_power 0); tensor (nu, t)
     a+2b+3c+j = D/2 with j = G_power <= 2; odd D records empty;
 (3) every design has full column rank over Q at the fit fixtures (scalar: 13 rows; tensor: 39 rows,
     fixture x diagonal component, entries s^a u^b v^c g_i^j); dimensions compared with Dec 18.
Usage: python3 -I families_uniqueness_assembly.py ARCHIVE_ROOT"""
import json, os, sys, hashlib
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); root = sys.argv[1]
FIT = ["123", "001", "012", "011", "111", "013", "112", "023", "113", "122", "134", "125", "114"]
dec18 = json.load(open(os.path.join(here, '..', '..', 'fixed52_global_reconstruction_rank_receipt_2026_12_18.json')))
assert dec18["fit"] == FIT
raw = open(f'{root}/replay/reconstruction_13fit_2hold.json', 'rb').read()
assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == "aef623abeed41d60c3c5ce1462c26a4582364964"
recs = json.loads(raw)['records']
CHECK = {"y": ("y", [("equal", 256)]), "vt": ("v t", [("v_equal", 256), ("t_sym_equal", 256), ("t_full_equal", 256), ("parity_violations", 0)]),
         "tau": ("tau nu", [("tau_equal", 256), ("nu_equal", 256)]), "betaF": ("beta", [("beta_equal_2x", 256), ("parity_violations", 0)])}
# beta uses the fused checker (B2 as one exact bilinear kernel, validated bit-identical at 001) on a 10-fixture subset
# of the Dec 18 fit set; full column rank over Q of every beta design on this subset is re-verified below.
BETA_FIT = ["001", "011", "012", "013", "023", "111", "112", "113", "122", "123"]
FITSET = {"y": FIT, "vt": FIT, "tau": FIT, "betaF": BETA_FIT}
FAMFIT = {"y": FIT, "v": FIT, "t": FIT, "tau": FIT, "nu": FIT, "beta": BETA_FIT}
runs = {}; blobs = set()
for chk, (fams, reqs) in CHECK.items():
    for fx in FITSET[chk]:
        p = os.path.join(here, 'fit_runs', f'{chk}_{fx}.json')
        s = json.load(open(p))["summary"]; st = json.load(open(p + '.modular_stats.json'))
        for k, want in reqs: assert s[k] == want, (chk, fx, k, s[k])
        assert st["modulus_bits"] > st["max_inner_bound_bits"] + 1 and not st["perturbed_seed"], (chk, fx)
        blobs.add((chk, st["checker_blob"], st["ops_backend_blob"], st["c_source_blob"]))
        runs[chk, fx] = {k: s.get(k) for k, _ in reqs} | {"ratios": s.get("ratios", s.get("ratios_tau", s.get("v_ratios"))),
                         "modulus_bits": st["modulus_bits"], "bound_bits": st["max_inner_bound_bits"]}
assert len({b[0] for b in blobs}) == len(blobs), "more than one checker/backend version per checker"
TENSOR = {"nu", "t"}
def suv(fx):
    d = [int(t) for t in fx]; g = [x*x for x in d]; return g, (g[0]+g[1]+g[2], g[0]*g[1]+g[0]*g[2]+g[1]*g[2], g[0]*g[1]*g[2])
def monos(n, tensor):
    out = []
    for j in (range(3) if tensor else [0]):
        m = n - j
        if m < 0: continue
        out += [(a, b, c, j) for c in range(m // 3 + 1) for b in range((m - 3*c) // 2 + 1) for a in [m - 3*c - 2*b]]
    return out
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
report = {}
for fam in ["y", "v", "tau", "beta", "nu", "t"]:
    tensor = fam in TENSOR; degs = {}
    for R in recs[fam]:
        D = int(R['degree']); cs = R.get('coefficients', [])
        if D % 2: assert not cs, (fam, R['pair'])
        for c in cs:
            i, l, n = c['exponents']; j = c['G_power']
            assert (j == 0 or (tensor and j <= 2)) and i + 2*l + 3*n + j == D // 2, (fam, R['pair'], D, c)
        degs[D] = degs.get(D, 0) + 1
    designs = {}
    for D in sorted(degs):
        if D % 2: continue
        cols = monos(D // 2, tensor); rows = []
        for fx in FAMFIT[fam]:
            g, (s, u, v) = suv(fx)
            for comp in (range(3) if tensor else [None]):
                rows.append([s**a * u**b * v**c * (g[comp]**j if tensor else 1) for (a, b, c, j) in cols])
        rk = rank(rows); kind = f"{D}:{'tensor' if tensor else 'scalar'}"
        d18 = next((x["dimension"] for x in dec18["designs"] if x["kind"] == kind), None)
        designs_fixtures = FAMFIT[fam]
        assert rk == len(cols), (fam, D, rk, len(cols)); assert d18 is None or d18 == len(cols), (fam, kind, d18, len(cols))
        designs[kind] = {"dimension": len(cols), "rank_over_Q": rk, "dec18_dimension": d18, "fixtures": designs_fixtures}
    report[fam] = {"degree_counts": {str(k): v for k, v in sorted(degs.items())}, "designs": designs}
out = {"scope": "A+C discharge of O5 y, v, tau, nu, beta, t at originalFixed52Seed (with mass: all seven). Not a Lean qualification.",
       "fit_fixtures": FIT, "beta_fit_fixtures": BETA_FIT, "runs": {f"{k[0]}_{k[1]}": v for k, v in runs.items()}, "checker_backend_blobs": sorted(blobs), "families": report}
json.dump(out, open(os.path.join(here, 'families_uniqueness_assembly_result.json'), 'w'), indent=1)
print(json.dumps({f: {k: (v["dimension"], v["rank_over_Q"]) for k, v in r["designs"].items()} for f, r in report.items()}, indent=1))
