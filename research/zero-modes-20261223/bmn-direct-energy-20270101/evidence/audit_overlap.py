#!/usr/bin/env python3
"""Cross-check existing independent reviewer sources and objects for the paired cone.
No original objects are reconstructed or replayed by this receipt audit."""
import csv, hashlib, json, pathlib, sys
from functools import lru_cache
P=pathlib.Path
if len(sys.argv)!=5:
    raise SystemExit('usage: audit_overlap.py PAIRED_CLOSURE AUTHOR_MEASURED REVIEW_MODULES REVIEW_LEDGER')
c,a,r,l=map(P,sys.argv[1:])
assert hashlib.sha256(r.read_bytes()).hexdigest()=='c912f79409af55176d5c3d19a80c220dfd290042f0d8e0a994a35b5c70e387c6'
assert hashlib.sha256(l.read_bytes()).hexdigest()=='83f45e0036327be9a62d7832464f2cce7f4a8c8cf156f725f2b0f450ba1f815f'
s=json.loads(c.read_text()); mods=s['seen']
def table(path):
    rows=list(csv.DictReader(path.open(),delimiter='\t'))
    assert len(rows)==len({row['module'] for row in rows})
    return {row['module']:row for row in rows}
author=table(a); review=table(r)
ledger={}
for line in l.read_text().splitlines():
    rec=json.loads(line); key=(rec['module'],rec['phase'])
    assert key not in ledger
    ledger[key]=rec
assert len(ledger)==1826
@lru_cache(None)
def cone(m):
    return {m}.union(*(cone(dep) for dep in mods[m]['im'] if dep in mods))
g='OAI.MathematicalPhysics.BFSS.GaugeCore'
d='OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQG0LiteralPhysicalSquare'
w='OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQE0b0WeightedSquareTransport'
cones={'gauge':cone(g),'direct':cone(d),'weighted':cone(w),'paired':set(mods)}
def checked(m):
    row=review[m]; src=mods[m]; auth=author[m]
    assert row['source_sha256_verified']==src['authorsha']
    assert row['author_object_sha256']==auth['object_sha256']
    if row['leanchecker_exit0']!='yes':
        assert row['reviewer_object_sha256']=='NOT_BUILT'
        assert (m,'build') not in ledger and (m,'check') not in ledger
        return False
    assert row['equal']=='True' and row['policy']==src['policy']=='S'
    assert row['reviewer_object_sha256']==auth['object_sha256']
    b=ledger[(m,'build')]; k=ledger[(m,'check')]
    assert b['key']==k['key'] and b['object']==k['object']==auth['object_sha256']
    assert b['warnings']==0 and b['policy']=='S'
    return True
ok={m for m in mods if checked(m)}
for name,subset in cones.items():
    print(name,len(subset),len(subset&ok),'missing',','.join(sorted(subset-ok)) or '-',
          file=sys.stderr)
assert len(ok)==229 and set(mods)-ok=={'MixedAnticommutators'}
assert cones['direct']<=ok and cones['gauge']<=ok and cones['weighted']<=ok
out=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
out.writerow(['module','source_sha256','author_object_sha256','reviewer_object_sha256','checker','gauge','direct','weighted','reviewer_build_key'])
for m in sorted(mods):
    out.writerow([m,mods[m]['authorsha'],author[m]['object_sha256'],
      review[m]['reviewer_object_sha256'],str(m in ok).lower(),
      *[str(m in cones[c]).lower() for c in ('gauge','direct','weighted')],
      ledger.get((m,'build'),{}).get('key','-')])
