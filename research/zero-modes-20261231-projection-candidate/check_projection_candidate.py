"""Exact rational and source checks only. Run from repository root with Python >=3.9.
If given the recovery checkout's data/closure.tsv, also check the quarter imports.
No Lean compilation or BFSS integral is performed.
"""
from fractions import Fraction as Q
from pathlib import Path
import csv
import hashlib
import json
import re
import sys

here = Path(__file__).resolve().parent
meta = json.loads((here / "source_bindings.json").read_bytes())


def need(test, message):
    if not test:
        raise ValueError(message)


for path, blob in meta["donors"].items():
    raw = Path(path).read_bytes()
    need(hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == blob, path)

trial = next(Path(p) for p in meta["donors"] if p.endswith("/BFSSFixed52TrialMargin.lean"))
lean = trial.read_text()
def rat(name):
    a,b = re.search(r"^def " + name + r" : ℚ := \((\d+)/(\d+) : ℚ\)$", lean, re.M).groups()
    return Q(int(a), int(b))
M,H,A = map(rat, ("Mq","Hq","Aq"))
need(min(M,H,A) > 0, "integral totals")
# Do not round the angular constant to 1.03.
cap = Q(5460479278593,5301606352000)  # previous check_fixed52_overlap.py
Sbar = Q(183777,250000)
capbar = Q(102997,100000)
need(cap < capbar < 2, "cutoff bound")
need(Sbar > Q(5,14) and (Sbar-Q(5,14))**2 > Q(1,7), "S")
Kbar = (2*Sbar/(2-capbar))**2
need(Kbar < Q(5743,2500), "refined absorption")
need((2*Sbar/(2-Q(102998,100000)))**2 > Q(5743,2500), "rounding control")
floors = {}
for label,K,e,b in [
    ("quarter",Q(66,25),Q(1,4),Q(1,225)),
    ("sharp",Q(23,10),Q(1,64),Q(2773,20000)),
    ("refined",Q(5743,2500),Q(1,64),Q(1397,10000))]:
    f = 1-K*(A+e*e*H)/M
    need(f > b, label)
    floors[label] = {"conservative":str(b), "float_display":float(f)}

# Geometric stability. For unit phi with distance <= 1/4 to psi,
# |<psi,phi>| >= 31/32. Bound the sine and the two components of P.
p = Q(1397,10000)
a = Q(31,32)
l,u,v = Q(37376,100000),Q(92753,100000),Q(24804,100000)
need(l*l < p and u*u > 1-p and v*v > 1-a*a, "geometric square roots")
overlap = a*l-v*u
need(overlap > 0 and overlap*overlap > Q(174,10000), "distance 1/4 stability")
delta = Q(38,100)
need(delta**2-delta**4/4 < p, "distance 0.38 stability")
need(Q(381,1000)**2-Q(381,1000)**4/4 > p, "distance 0.381 beyond this bound")

# Literal finite dimensional controls. H = diag(0,1) and psi = e2.
# A scaled kernel vector satisfies a norm floor but cannot have the required residual.
psi,k = (0,1),(2,0)
Hk = (0,k[1])
res = tuple(x-y for x,y in zip(psi,k))
need(Hk == (0,0) and sum(x*x for x in k) > 1 and res[0] != 0, "scaled kernel control")
# H = [[0,1],[0,0]], psi=e2. Pairing estimate c=0 holds on the range,
# but no decomposition into range plus kernel can represent e2.
basis = [(1,0),(0,1)]
images = [(x[1],0) for x in basis]
need(all(sum(a*b for a,b in zip(psi,y)) == 0 for y in images) and
     images == [(0,0),(1,0)] and psi[1] != 0, "nonsymmetric control")

new = {}
for path in sorted((here/"lean").glob("*.lean")):
    s = path.read_text()
    need(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", s), path)
    new[path.stem] = re.findall(r"^import (\S+)$",s,re.M)
    need("#print axioms " in s,"axiom print missing "+path.name)

def leaves(root):
    seen, external = set(),set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        if name not in new:
            external.add(name)
        else:
            for dep in new[name]:
                visit(dep)
    visit(root)
    return sorted(external)

quarter = leaves("ProjectionTrial")
need("SharpHardy" not in quarter, "quarter unexpectedly imports sharper branch")
if len(sys.argv) == 2:
    closure = Path(sys.argv[1])
    need(hashlib.sha256(closure.read_bytes()).hexdigest() ==
         "15e13e90d5726b835a13354d0b080b7fb97d45dc9f82f704a4ff3eb88a4e9d91", "closure pin")
    with closure.open() as f:
        modules = {r["module"] for r in csv.DictReader(f,delimiter="\t")}
    need(set(quarter) <= modules, "quarter imports outside declared donor closure")

print(json.dumps({"scope":"exact scalar arithmetic, donor bytes, import listing and finite controls; no Lean",
                  "source_pins_checked":len(meta["donors"]),
                  "candidate_modules":new, "quarter_import_leaves":quarter,
                  "quarter_leaves_checked_against_table":len(sys.argv)==2,
                  "refined_K_upper":str(Kbar), "floors":floors,
                  "distance_1_4_overlap_floor":str(Q(174,10000)),
                  "distance_0_38_positive_overlap":True,
                  "controls":["cap rounded up another 1/100000", "scaled kernel vector", "nonsymmetric H",
                              "0.381 beyond geometric lower-bound tolerance"]},
                 sort_keys=True,indent=2))
