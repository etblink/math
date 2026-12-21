"""Exact cross-check: the Lean data module BFSSFixed52TrialRows.lean (consumed by massPoly, famPoly yPair and
rowsScal/rowsMat of tauRows, nuRows, tRows, betaRows, vRows in the BW-qualified chain) encodes record-for-record
the same polynomials as reconstruction_13fit_2hold.json (blob aef623ab), the reference the exact checkers compare
against. Usage: python3 -I trialrows_crosscheck.py ARCHIVE_ROOT"""
import json, re, sys, os, hashlib
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); root = sys.argv[1]
lean = open(os.path.join(here, '..', 'BFSSFixed52TrialRows.lean')).read()
raw = open(f'{root}/replay/reconstruction_13fit_2hold.json', 'rb').read()
assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == "aef623abeed41d60c3c5ce1462c26a4582364964"
recs = json.loads(raw)['records']
blk = re.compile(r"def (\w+)_(\d+) : \(Sec × Sec\) × List Row :=\s*\(\(\((\d+), (\d+)\), \((\d+), (\d+)\)\), \[(.*?)\]\)", re.S)
row = re.compile(r"\(\((\d+), (\d+), (\d+)\), (\d+), \((-?\d+)(?:/(\d+))? : ℚ\)\)")
L = {}
for fam, idx, a1, a2, b1, b2, body in blk.findall(lean):
    rows = sorted(((int(i), int(l), int(n)), int(gp), F(int(num), int(den) if den else 1)) for i, l, n, gp, num, den in row.findall(body))
    L.setdefault(fam, {})[(int(a1), int(a2)), (int(b1), int(b2))] = rows
res = {}
for fam in ["mass", "y", "v", "tau", "beta", "nu", "t"]:
    J = {}
    for R in recs[fam]:
        a, b = (tuple(int(t) for t in z.split(',')) for z in R['pair'])
        J[a, b] = sorted((tuple(c['exponents']), int(c['G_power']), F(c['coefficient'])) for c in R.get('coefficients', []))
    res[fam] = {"json_records": len(J), "lean_records": len(L.get(fam, {})), "identical": J == L.get(fam, {})}
    assert res[fam]["identical"], fam
print(json.dumps(res, indent=1)); json.dump(res, open(os.path.join(here, 'trialrows_crosscheck_result.json'), 'w'), indent=1)
