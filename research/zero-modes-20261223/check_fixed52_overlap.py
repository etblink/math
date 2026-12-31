"""Exact scalar part of the FIXED52 overlap reading. No Lean proof or integrals.
From repo root: python -I research/zero-modes-20261223/check_fixed52_overlap.py
"""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import re


def require(test, name):
    if not test:
        raise ValueError(name)


base = "research/computational/python-first-20261124/bfss-physical-implication/local-exact/"
pins = {
    base + "BFSSFixed52TrialMargin.lean": "1bb50f3fd8b40bf9a6713712bb143a87360b371431e584d4260c01c9745e5f38",
    base + "BFSSFixed52ScalarMargin.lean": "a77fea36b9c342bf3e5df315581d2173a93053b260c0539a9825e9eca3c008c1",
    "research/zero-modes-claude-reduced-20261229/lean/SharpHardy.lean":
        "7ec031c4c614d78f6ab05b69be6137434706801de407ed0cfc5f5798766d16bd",
    "research/zero-modes-claude-angular-20261229/lean/AngularScalar.lean":
        "591749b5ba96815c302e61c2cc778ddfa43f388920a975945e7da3ffa0371602",
}
for path, h in pins.items():
    require(hashlib.sha256(Path(path).read_bytes()).hexdigest() == h, path)


def rational(file, name):
    text = Path(base + "BFSSFixed52" + file + "Margin.lean").read_text()
    a, b = re.findall(r"^def " + name + r" : ℚ := \(?(\d+) */ *(\d+)(?: : ℚ\))?$", text, re.M)[0]
    return F(int(a), int(b))


M, H, A = [rational("Trial", n) for n in ("Mq", "Hq", "Aq")]
require(min(M, H, A) > 0, "positivity")
historical = [rational("Scalar", "replay" + n) for n in ("Mass", "OrdinaryEnergy", "RadialEnergy")]
require([M, H, A] == historical, "agreement of both rational sources")


def floor(k, eps):
    return 1 - k * (A + eps**2 * H) / M


quarter = floor(F(66, 25), F(1, 4))
require(quarter == rational("Scalar", "replayKernelFloor") > F(1, 225), "quarter floor")
# Hand transcription of the four affine terms of SharpHardy.aff at (1, 1/9).
terms = [(2916, 0, F(50922, 1000)), (100, 64, F(9798, 1000)),
         (2628, 576, F(4899, 100)), (4, 256, F(5656, 1000))]
cap = sum((F(8*a + b, 9)/q + q)/224 for a, b, q in terms)
require(cap == F(5460479278593, 5301606352000) < 2, "cap")
s = F(183777, 250000)
require(s > F(5, 14) and (s - F(5, 14))**2 > F(1, 7), "S upper bound")
k = (2*s/(2-cap))**2
k0 = F(5743, 2500)
eps = F(1, 64)
target = F(1397, 10000)
require(k < k0 < F(23, 10) and floor(k0, eps) > target, "improved floor")
require(floor(F(23, 10), 0) < target, "coarser constant cannot certify this floor here")
require(floor(k0, 2*eps) < target, "coarser regulator cannot certify this floor here")
require((2*s/(2-F(103, 100)))**2 > k0, "rounding cap too early loses bound")
require(1 - k0*(A + eps*H)/M < target, "wrong regulator power")


def interval(q):
    d = 10**12
    j = q.numerator*d//q.denominator
    return [str(F(j, d)), str(F(j+1, d))]


values = {"quarter": quarter, "K23_limit": floor(F(23, 10), 0), "cap": cap,
          "K_upper": k, "finite_floor": floor(k0, eps), "surplus_over_target": floor(k0, eps)-target}
print(json.dumps(dict(scope="scalar checks only", inputs=pins, agreed_totals=3,
                      rounded_K=str(k0), epsilon=str(eps), target=str(target),
                      intervals={name: interval(val) for name, val in values.items()},
                      controls=["K=23/10", "epsilon=1/32", "cap=103/100", "linear epsilon"]),
                 indent=2, sort_keys=True))
