#!/usr/bin/env python3
"""Check the scalar totals in the qualified BW source, not the literal trial.
Run from repo root: python research/zero-modes-20261223/check_bw_margin.py
Or pass the path of the pinned source explicitly.
"""
import hashlib
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path

p = Path(sys.argv[1] if len(sys.argv) > 1 else "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialMargin.lean")
raw = p.read_bytes()
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == "99749db50a0ad25b41b985ccd3a81a15da38d8da"
s = raw.decode()
def total(name):
    a, b = re.search(r"^def " + name + r" : ℚ := \((-?\d+)/(\d+) : ℚ\)$", s, re.M).groups()
    return F(int(a), int(b))
def chunks(name):
    data = re.search(r"^def qs_" + name + r" : List ℚ := \[(.*)\]$", s, re.M).group(1)
    return [F(int(a), int(b)) for a,b in re.findall(r"\((-?\d+)/(\d+) : ℚ\)", data)]
M,H,A = map(total, ("Mq", "Hq", "Aq"))
assert M == sum(chunks("mass")) and H == sum(chunks("H")) and A == sum(chunks("aux"))
assert min(M,H,A) > 0
q = A/M
r = (A+H/16)/M
bounds = {"A/M":q, "H/M":H/M, "quarter_ratio":r, "BW_slack":1-F(66,25)*r,
          "BX_slack":1-F(66,25)*q, "sharp_slack":1-F(23,10)*q}
assert F(37448,100000) < q < F(37450,100000)
assert F(4,1000) < bounds["BW_slack"] < F(5,1000)
assert F(11,1000) < bounds["BX_slack"] < F(12,1000)
assert F(138,1000) < bounds["sharp_slack"] < F(140,1000)
# Wrong energy normalization (epsilon instead of epsilon squared) fails BW.
assert 66*(A+H/4) >= 25*M
# A 2% increase of the auxiliary part fails BW.
assert 66*(F(102,100)*A+H/16) >= 25*M
def interval(x):
    lo = (x.numerator*10**10)//x.denominator
    return [str(F(lo,10**10)), str(F(lo+1,10**10))]
print(json.dumps({"source_blob":"99749db50a0ad25b41b985ccd3a81a15da38d8da", "chunk_counts":[len(chunks(k)) for k in ("mass","H","aux")],
    "rational_intervals":{k:interval(v) for k,v in bounds.items()},
    "decimal_display":{k:format(float(v),".10f") for k,v in bounds.items()},
    "controls":{"epsilon_instead_of_epsilon_squared":"rejected","two_percent_aux_increase":"rejected"}}, indent=2))
