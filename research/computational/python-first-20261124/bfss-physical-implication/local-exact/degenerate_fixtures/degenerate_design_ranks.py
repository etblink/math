"""Exact identifiability of the FIXED52 O5 evaluation designs from degenerate fixtures (evidence C, exact over Q).
A fixture is a diagonal x with singular values (d0, d1, d2); designs use g = (d0^2, d1^2, d2^2) and the
invariant basis s^a u^b v^c z^j with a + 2b + 3c + j = n (z = g_k on the tensor axis k), exactly as in
fixed52_global_reconstruction_control.py (19 design kinds, 1 to 30 columns).
Classes of fixtures: 'repeated' (two equal d, none zero), 'zero' (some d = 0), 'degenerate' (either),
'generic' (distinct, nonzero). For each design kind and class, the rank over Q of the rows from all
fixtures with digits 0..12 in that class is the maximal identifiable dimension: if it is below the
column count, no design within the class identifies the polynomial (no choice of more fixtures helps).
Analytic reading: a polynomial vanishing on the degenerate locus is a multiple of the discriminant
Delta(s,u,v) (weighted degree 6) for 'repeated', of v (degree 3) for 'zero', of Delta*v (degree 9) for both;
on repeated points the tensor values with j = 0, 1, 2 lose independence (two distinct eigenvalues)."""
import itertools as it, json, sys
from fractions import Fraction as F
from math import prod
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
def cls(d):
    if 0 in d: return 'zero'
    if len(set(d)) < 3: return 'repeated'
    return 'generic'
tags = [t for t in it.combinations_with_replacement(range(13), 3) if any(t)]
FIT = '123 001 012 011 111 013 112 023 113 122 134 125 114'.split()
out = {'fixture_digits': '0..12', 'kinds': {}, 'fit_fixture_classes': {t: cls(tuple(map(int, t))) for t in FIT}}
for kind in KINDS:
    d, typ = kind.split(':'); n = int(d) // 2; mat = typ == 'tensor'; terms = invariant_basis(n, mat); ncol = len(terms)
    res = {'columns': ncol}
    for name, pred in (('repeated', lambda c: c == 'repeated'), ('zero', lambda c: c == 'zero'),
                       ('degenerate', lambda c: c != 'generic'), ('all', lambda c: True)):
        rows = [row(tuple(x * x for x in t), k, terms) for t in tags if pred(cls(t)) for k in (range(3) if mat else (None,))]
        res[name] = rank(rows)
    fitdeg = [t for t in FIT if cls(tuple(map(int, t))) != 'generic']
    res['fit_degenerate_only'] = rank([row(tuple(int(c) ** 2 for c in t), k, terms) for t in fitdeg for k in (range(3) if mat else (None,))])
    res['degenerate_identifies'] = res['degenerate'] == ncol
    out['kinds'][kind] = res
    print(kind, res, flush=True)
Path(__file__).with_name('degenerate_design_ranks.json').write_text(json.dumps(out, indent=1) + '\n')
