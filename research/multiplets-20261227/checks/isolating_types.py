"""Exact: which rotation types occur in S x T_l for exactly one even l (T_l = (l,0,0,0)). Computed for even l from 0 to 10.
Uses the character code of representation_checks.py (part A)."""
import os
from collections import defaultdict
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "representation_checks.py")).read()
exec(src[:src.index('print("A. types')])
T = {l: tensor((2 * l, 0, 0, 0)) for l in range(15)}
where = defaultdict(set)
for l, t in T.items():
    for k in t: where[k].add(l)
for l in range(0, 11, 2):
    only = sorted((k for k in T[l] if {m for m in where[k] if m % 2 == 0} == {l}), reverse=True)
    print(l, [tuple(str(Fraction(x, 2)) for x in k) for k in only])
    if l == 0: assert not only
    else: assert {(2 * l, 2, 0, 0), (2 * l, 2, 2, 2), (2 * l, 4, 0, 0)} <= set(only) and T[l][(2 * l, 2, 0, 0)] == 1
print("PASS")
