"""Rank in formal row-monomial coordinates, not a proof of independence on Fock space."""
import json,sys,hashlib
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='1737fd8df46d561530ccc7b8cd3d7f3bc223148d'
rows=json.loads(raw)['rows'];keys=sorted({(r['width'],r['degree']) for r in rows})
def rank(n):
 pivots={};N=0
 for w,d in keys:
  for k in range((n-d)//2+1):
   v=defaultdict(F)
   for r in rows:
    if (r['width'],r['degree'])!=(w,d):continue
    e=r['exponents'];coord=(r['seed'],r['power'],e[0]+k,e[1],e[2])
    v[coord]+=F(r['coefficient'])
   v={q:c for q,c in v.items() if c}
   N+=1
   while v:
    q=min(v);c=v[q]
    if q not in pivots:
     pivots[q]={p:x/c for p,x in v.items()}
     break
    for p,x in pivots[q].items():
     v[p]=v.get(p,F(0))-c*x
     if not v[p]:del v[p]
 return N,len(pivots)
out={n:rank(n) for n in (8,10,12,14,16)}
assert [r for _,r in out.values()]==[26,38,50,62,74]
print(json.dumps(out,indent=2))
