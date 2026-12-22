"""Per-family, per-width-block and per-section-pair breakdown of the frozen
FIXED52 totals (mass, H, aux = literalA up to the common scale).

Re-executes the assembly of ../audit_mgf_integral.py (pinned inputs, exact
rationals) with the contribution loop instrumented. Does not write
audit_mgf_integral.json. Usage: python3 -I family_breakdown.py [DATA_DIR], where
DATA_DIR holds the pinned inputs (reconstruction_13fit_2hold.json, the manifest at
DATA_DIR/../LITERAL_FIXED52_TRIAL_001.json and reconstructed_grouped_integral.json);
only data is read from it, the code is the repository's audit source. Purpose: cancellation factors for the enclosure
route. Evidence label C (exact computation on the frozen reconstruction).
"""
import json, sys, hashlib
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
HERE = Path(__file__).resolve().parent
SRC = HERE.parent / 'audit_mgf_integral.py'
src = SRC.read_text()
src_blob = hashlib.sha1(b'blob ' + str(len(src.encode())).encode() + b'\0' + src.encode()).hexdigest()
head, sep, _ = src.partition("report={'scope'")
assert sep, 'report line not found'
old_calc = """ def calc(f,fac=1,tag='scalar',a=left,b=right,shift=(0,0,0),padd=0,which='common'):
  for r in rows(f,a,b):
   e=tuple(i+j for i,j in zip(r['exponents'],shift));p=r['G_power']+padd;co=F(r['coefficient'])*fac
   if which=='mass':B['mass']+=co*moment(w1,w2,e,p,tag)
   elif which=='aux':B['aux']+=co*moment(w1,w2,e,p,tag)
   else:
    B['H']+=co*moment(w1,w2,e,p,tag);B['aux']+=co*moment(w1,w2,(e[0]+1,e[1],e[2]),p,tag)
"""
new_calc = """ def calc(f,fac=1,tag='scalar',a=left,b=right,shift=(0,0,0),padd=0,which='common'):
  lab=f'{f}|{tag}|{fac}|{shift}|{padd}|{a==right and b==left and a!=b}'
  for r in rows(f,a,b):
   e=tuple(i+j for i,j in zip(r['exponents'],shift));p=r['G_power']+padd;co=F(r['coefficient'])*fac
   if which=='mass':
    v=co*moment(w1,w2,e,p,tag);B['mass']+=v;FAM[lab]['mass']+=v;PAIR[left,right]['mass']+=v;ROWABS['mass']+=abs(v)
   elif which=='aux':
    v=co*moment(w1,w2,e,p,tag);B['aux']+=v;FAM[lab]['aux']+=v;PAIR[left,right]['aux']+=v;ROWABS['aux']+=abs(v)
   else:
    vh=co*moment(w1,w2,e,p,tag);va=co*moment(w1,w2,(e[0]+1,e[1],e[2]),p,tag)
    B['H']+=vh;B['aux']+=va;FAM[lab]['H']+=vh;FAM[lab]['aux']+=va
    PAIR[left,right]['H']+=vh;PAIR[left,right]['aux']+=va;ROWABS['H']+=abs(vh);ROWABS['aux']+=abs(va)
"""
assert old_calc in head, 'calc block changed; refusing to run'
head = head.replace(old_calc, new_calc)
DATA = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else SRC.parent  # pinned inputs; load() checks blob pins
g = {'__file__': str(DATA / 'audit_mgf_integral.py'), '__name__': 'family_breakdown_exec',
     'FAM': defaultdict(lambda: defaultdict(F)), 'PAIR': defaultdict(lambda: defaultdict(F)),
     'ROWABS': defaultdict(F)}
exec(compile(head, str(SRC), 'exec'), g)
blocks = g['blocks']; FAM = g['FAM']; PAIR = g['PAIR']; ROWABS = g['ROWABS']
ref = json.loads((SRC.parent / 'audit_mgf_integral.json').read_text())
T = {n: sum(b[n] for b in blocks.values()) for n in ('mass', 'H', 'aux')}
assert all(T[n] == F(ref['totals'][n]) for n in T), 'totals differ from pinned audit'
fl = lambda x: float(x)
out = {'scope': __doc__.strip().splitlines()[0], 'audit_source_blob': src_blob,
       'totals_match_pinned_audit': True,
       'ratios': {'A/M': fl(T['aux'] / T['mass']), 'H/M': fl(T['H'] / T['mass']),
                  '(A+H/16)/M': fl((T['aux'] + T['H'] / 16) / T['mass'])},
       'families': {}, 'cancellation': {}}
fam_tot = defaultdict(lambda: defaultdict(F))
for lab, d in FAM.items():
    f = lab.split('|')[0]
    for n, v in d.items(): fam_tot[f][n] += v
    out['families'][lab] = {n: fl(v / T[n]) for n, v in d.items()}
out['family_totals_share'] = {f: {n: fl(v / T[n]) for n, v in d.items()} for f, d in fam_tot.items()}
for n in T:
    out['cancellation'][n] = {
        'kappa_width_blocks': fl(sum(abs(b[n]) for b in blocks.values()) / abs(T[n])),
        'kappa_families': fl(sum(abs(d[n]) for d in fam_tot.values()) / abs(T[n])),
        'kappa_section_pairs': fl(sum(abs(d[n]) for d in PAIR.values()) / abs(T[n])),
        'kappa_rows': fl(ROWABS[n] / abs(T[n]))}
# Section-drop test with Minkowski accounting (seminorms sqrt(A), sqrt(M)):
# psi = psi' + delta, delta = sections in D. Uses only the frozen pair data.
import math, itertools
secs = sorted({l for l, _ in PAIR})
def restr(S, n): return sum(PAIR[l, r][n] for l in S for r in S)
CH = (36 + 8 * math.sqrt(14)) / 25
drops = []
for k in (1, 2):
    for D in itertools.combinations(secs, k):
        Sp = [x for x in secs if x not in D]
        Ap, Mp, Ad, Md = (fl(restr(Sp, 'aux')), fl(restr(Sp, 'mass')), fl(restr(list(D), 'aux')), fl(restr(list(D), 'mass')))
        if min(Ap, Mp, Ad, Md) < 0: drops.append({'drop': D, 'nonpsd': True}); continue
        Aup = (math.sqrt(Ap) + math.sqrt(Ad)) ** 2; Mlo = max(0.0, math.sqrt(Mp) - math.sqrt(Md)) ** 2
        drops.append({'drop': D, 'A_delta/A': Ad / fl(T['aux']), 'M_delta/M': Md / fl(T['mass']),
                      'minkowski_floor': 1 - CH * Aup / Mlo if Mlo > 0 else None})
drops.sort(key=lambda d: -(d.get('minkowski_floor') or -9))
out['section_drop_minkowski'] = {'sections': secs, 'best_10': drops[:10],
    'any_positive_floor': any((d.get('minkowski_floor') or -1) > 0 for d in drops)}
out['pair_matrix_aux_over_A'] = {f'{l}|{r}': fl(PAIR[l, r]['aux'] / T['aux']) for l, r in PAIR}
out['pair_matrix_mass_over_M'] = {f'{l}|{r}': fl(PAIR[l, r]['mass'] / T['mass']) for l, r in PAIR}
(HERE / 'family_breakdown.json').write_text(json.dumps(out, indent=1) + '\n')
print(json.dumps({k: out[k] for k in ('ratios', 'family_totals_share', 'cancellation', 'section_drop_minkowski')}, indent=1, default=str))
