"""Minimal number of expensive fixtures needed when every cheap fixture is used (evidence C, exact over Q).
Cheap class (from degenerate_cost_proxy.json): fixtures with a zero singular value or all three equal
(cyclic dimension 9-25 in the singlet model; 151 generic, 139 for two equal nonzero values).
For each design kind: rank of all cheap rows (digits 0..12), deficiency, and the smallest number of
expensive fixtures (greedy over generic and repeated-nonzero fixtures with digits <= 6; greedy gives an
upper bound, ceil(deficiency / rows per fixture) a lower bound)."""
import itertools as it, json, sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from fixed52_global_reconstruction_control import invariant_basis, row
KINDS = ['0:scalar', '2:scalar', '4:scalar', '6:scalar', '8:scalar', '10:scalar', '12:scalar', '14:scalar', '16:scalar', '18:scalar',
         '2:tensor', '4:tensor', '6:tensor', '8:tensor', '10:tensor', '12:tensor', '14:tensor', '16:tensor', '18:tensor']
def rank(rows):
    M = [[F(x) for x in r] for r in rows]; rk = 0; nc = len(M[0]) if M else 0
    for c in range(nc):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; pv = M[rk][c]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / pv; M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
cheap = [t for t in it.combinations_with_replacement(range(13), 3) if any(t) and (0 in t or len(set(t)) == 1)]
expensive = [t for t in it.combinations_with_replacement(range(1, 7), 3) if len(set(t)) > 1]
out = {}
for kind in KINDS:
    d, typ = kind.split(':'); n = int(d) // 2; mat = typ == 'tensor'; terms = invariant_basis(n, mat); ks = list(range(3)) if mat else [None]
    rows = [row(tuple(x * x for x in t), k, terms) for t in cheap for k in ks]
    r0 = rank(rows); chosen = []
    while rank(rows) < len(terms):
        best = max(expensive, key=lambda t: rank(rows + [row(tuple(x * x for x in t), k, terms) for k in ks]))
        rows += [row(tuple(x * x for x in best), k, terms) for k in ks]; chosen.append(''.join(map(str, best)))
    defi = len(terms) - r0
    out[kind] = {'columns': len(terms), 'cheap_rank': r0, 'deficiency': defi,
                 'lower_bound_expensive': -(-defi // len(ks)), 'greedy_expensive': len(chosen), 'greedy_choice': chosen}
    print(kind, out[kind], flush=True)
Path(__file__).with_name('cheap_class_designs.json').write_text(json.dumps(out, indent=1) + '\n')
