"""Exact scalar envelope for the literal FIXED52 trial (A+C, not Lean).
From repo root: python -I research/zero-modes-20261223/check_fixed52_localization.py
The associated note derives the bound from the seven-family result and Gaussian profile.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib
import json
import math
import re

PINS = {
  "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialRows.lean": "9affc5bc8856e63a7c57879f5c7b9c6526cb839f",
  "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialAssembly.lean": "cc9d0f8d4151e40f58b3c1a7557a081d2a40db25",
  "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52MassBridge.lean": "160dbd5175d21496a2da05c144c9121a8092fd3a",
  "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52GramInvariants.lean": "2b9cf43e4fbbe686e055a5f08415b21bf50a39d2",
  "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52GaussianProfile.lean": "aeeabef7f50128c70aa6c5267de01e3eed099c29",
  "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52PolynomialCores.lean": "13807f90e711af6b2d9d807bc3abab3d2ece7f3b",
  "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialMargin.lean": "99749db50a0ad25b41b985ccd3a81a15da38d8da",
  "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52ScalarMargin.lean": "f334657404b35f5dc419dbaec6fb4082655c4a0c",
  "lean/OAI/MathematicalPhysics/BFSS/Core.lean": "9882359ced78b0a3bd7e2f057974bd0a031b3e60",
  "research/zero-modes-claude-mixed-20261230/lean/MixedRecords.lean": "1edb5cae0d1dd5c1b26886b213c2694998aafa32",
  "research/computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52GaussianVolume.lean": "cdd20630b4691635af97f21cc83158bbde08c2a1"
}


def require(test, message):
    if not test:
        raise ValueError(message)


for p,h in PINS.items():
    raw = Path(p).read_bytes()
    require(hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == h, p)


def load(name):
    return next(Path(p).read_text() for p in PINS if p.endswith("/"+name))


row_pattern = r"\(\((\d+), (\d+), (\d+)\), (\d+), \((-?\d+)(?:/(\d+))? : ℚ\)\)"
record_pattern = r"def mass_(\d+) : \(Sec × Sec\) × List Row :=\s+\(\(\((\d+), (\d+)\), \((\d+), (\d+)\)\), \[([^\]]*)\]\)"
S = [(w,d) for w in (0,1) for d in range(1,9)]


def parse(text):
    declared = re.findall(r"^def mass_(\d+) :", text, re.M)
    keys = re.search(r"^def rec_mass : List \(\(Sec × Sec\) × List Row\) := \[([^\]]*)\]",text,re.M).group(1)
    recs = re.findall(record_pattern, text)
    require(declared == [str(j) for j in range(136)] == [x[0] for x in recs], "mass declarations")
    require(keys.split(", ") == ["mass_"+str(j) for j in range(136)], "mass record list")
    coverage, C, count, integers = [], {d:F(0) for d in range(1,9)}, 0, 0
    for _,w,d,W,D,body in recs:
        left,right = (int(w),int(d)), (int(W),int(D))
        coverage.append((left,right))
        rows = re.findall(row_pattern,body)
        require(re.sub(row_pattern,"",body).replace(",","").strip()=="", "unparsed coefficient")
        require(len(rows)==body.count(": ℚ"), "row count")
        exponents = set()
        for i,l,n,gram,num,den in rows:
            i,l,n,gram = map(int,(i,l,n,gram))
            k = i+2*l+3*n
            require(k in C and 2*k == left[1]+right[1] and gram == 0, "degree or Gram power")
            require((i,l,n) not in exponents, "repeated monomial")
            exponents.add((i,l,n))
            count += 1
            integers += den == ""
            # Bounds on the three elementary eigenvalue polynomials:
            # s=r^2, 0<=u<=s^2/3, 0<=v<=s^3/27.
            C[k] += (1 if left==right else 2)*abs(F(int(num),int(den or "1")))/3**l/27**n
    require(coverage == list(combinations_with_replacement(S,2)), "section pairs")
    require(count==348 and integers==3, "missing coefficient")
    return C, count, integers


table = load("BFSSFixed52TrialRows.lean")
C, count, integers = parse(table)
# Keep the parser honest about coefficients written as integers.
controls = {}
for name, bad in {
    "integer-only parser omission": re.sub(r"\s*\(\(\d+, \d+, \d+\), \d+, \(-?\d+ : ℚ\)\),?", "", table, count=1),
    "wrong Gram power": table.replace("((1, 0, 0), 0,", "((1, 0, 0), 1,", 1),
    "wrong pair": table.replace("(((0, 1), (0, 2)), [","(((0, 1), (0, 1)), [",1),
}.items():
    try:
        parse(bad)
    except ValueError as e:
        controls[name]=str(e)
    else:
        raise ValueError("missed control "+name)


def total(file,name):
    a,b = re.search(r"^def "+name+r" : ℚ := \(?(\d+) */ *(\d+)(?: : ℚ\))?$",load(file),re.M).groups()
    return F(int(a),int(b))


M = total("BFSSFixed52TrialMargin.lean","Mq")
require(M > 0 and M == total("BFSSFixed52ScalarMargin.lean","replayMass"), "mass total")
b = F(29,20)
t = b/4
c = b-t
def rising(k):
    return math.prod(F(27,2)+i for i in range(k))


# The exact ratio of the integrated isotropic envelope at t=b/4
# to the actual mass CommonScale(b)*Mq. No sqrt rounding.
D = sum(C[k]*rising(k)*2**(27+2*k)/b**(13+k) for k in C)/M
require(D < 44*10**18, "prefactor")


def exp_lower(x):
    # Positive Taylor coefficients give a certified lower bound for exp(x).
    require(x>=0,"Taylor sign")
    term=acc=F(1)
    for j in range(1,101):
        term*=x/j
        acc+=term
    return acc


def tail(U):
    return D/exp_lower(c*U)


require(tail(42)<F(2,3), "moment tail")
require(42+F(2,3)/c < 43, "second moment by layer cake")
require(tail(49)<F(1,3000), "radius 7")
require(tail(64)<F(3,10**11), "radius 8")
# |<psi,kappa>| <= ||M_R kappa|| + ||(1-M_R)psi||.
# The following are rational square root enclosures.
q = F(1397,10000)
lo = F(37376,100000)
require(lo*lo<q, "overlap square root")
local = {}
for R, tail_bar, root_bar, bq, b_old in [
    (7,F(1,3000),F(183,10000),F(126,1000),F(23,10000)),
    (8,F(3,10**11),F(6,10**6),F(13969,100000),F(444,100000))]:
    require(tail_bar<root_bar**2, "tail square root")
    require(lo>root_bar and (lo-root_bar)**2>bq, "refined local floor")
    require(F(1,15)>root_bar and (F(1,15)-root_bar)**2>b_old, "BW local floor")
    local[str(R)]={"probability_outside_trial_lt":str(tail_bar),
                  "localized_normalized_kernel_mass_gt":str(bq),
                  "BW_only_localized_normalized_kernel_mass_gt":str(b_old)}


print(json.dumps({"scope":"exact arithmetic on pinned mass polynomials; analysis required for interpretation; no Lean",
                  "pins":PINS,"unordered_pairs":136,"ordered_pairs":256,
                  "nonzero_coefficients_parsed":count,"integer_coefficients":integers,
                  "envelope_coefficients":{str(k):str(v) for k,v in C.items()},
                  "prefactor_upper":str(44*10**18),"exponent":str(c),
                  "second_moment_upper":"43",
                  "tail_float_display":{str(u):float(tail(u)) for u in (42,49,64)},
                  "localization":local,"controls":controls},indent=2,sort_keys=True))
