"""What the reduced certificate still needs from the native Fock model, against the FIXED52 route.

Exact counts (C) from frozen files: cores, fixtures, families. The final operator-application totals
use an explicit counting model (H), not a measurement. No contraction is run.
Usage: cost_scope.py LOCAL_EXACT_DIR LITERAL_FIRST_JET.lean TRIAL_SCOPE.json
"""
import json, re, sys
from pathlib import Path
L = Path(sys.argv[1]); scope = json.load(open(sys.argv[3])); S = set(scope['sections'])
rows = re.findall(r'⟨(\d+), \.(\w+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (-?\d+)⟩', Path(sys.argv[2]).read_text().split('def rows : List Row')[1].split(']')[0])
assert len(rows) == 52
sel = [r for r in rows if f'{r[6]},{r[8]}' in S]; assert len(sel) == 41
cores = lambda R: sorted({(r[1], int(r[2])) for r in R})
print('cores of 52 rows:', cores(rows)); print('cores of 41 rows:', cores(sel)); assert cores(rows) == cores(sel)
rec = json.load(open(L / 'reconstruction_13fit_2hold.json'))['records']
des = json.load(open(L / 'degenerate_fixtures/cheap_class_designs.json'))
def fixtures(f, chosen):
    kind = 'tensor' if f in ('nu', 't') else 'scalar'; best = (0, None)
    for r in rec[f]:
        if not r.get('coefficients') or (chosen and r['pair'] not in scope['selected_pairs'][f]): continue
        key = f"{r['degree']}:{kind}"
        if des[key]['greedy_expensive'] > best[0]: best = (des[key]['greedy_expensive'], key)
    return best
out = {}
for f in ('mass', 'y', 'v', 'tau', 'beta', 'nu', 't'):
    a = fixtures(f, False); b = fixtures(f, True) if scope['selected_pairs'][f] else (0, None)
    out[f] = (a, b); print(f'{f:5s} expensive fixtures: original {a}, reduced {b}')
# counting model (H): applications of one quadratic (or shifted) operator per expensive fixture
base = 130          # undifferentiated chains incl. Phi and H3 construction (kernel pilot memo, 2026-12-21)
chain = 6 + 5 + 5   # Y-steps of the S, Phi, H3 chains; a derivative chain costs two applications per step
deriv = 27 * 2 * chain; b1 = 27 * len(cores(rows))   # B_e on 12 differentiated (beta) or plain (t) cores
def total(i):
    m = {f: v[i][0] for f, v in out.items()}
    return base * max(m.values()) + deriv * max(m['tau'], m['beta'], m['nu']) + b1 * (m['beta'] + m['t'])
print('model operator applications: original', total(0), 'reduced', total(1), 'ratio %.3f' % (total(1) / total(0)))
s = {'original, 23/10': 1 - 2.3 * 0.37448782711581, 'original, 66/25': 1 - 2.64 * 0.37448782711581,
     'reduced deg 14, 23/10': scope['conditional_floor_float']}
print('relative slack:', {k: round(v, 5) for k, v in s.items()})
n = [(f, r['degree']) for f in ('mass', 'tau', 'beta', 'y', 'v') for r in rec[f] if r['pair'] in scope['selected_pairs'][f]]
assert len(n) == 193
need = lambda d: des[f'{d}:scalar']['greedy_expensive']
print('selected records by expensive fixtures needed:', {k: sum(need(d) == k for _, d in n) for k in range(7)})
