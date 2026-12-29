# Bounded second search: all 14-section deletions at one fresh four-width point,
# then coordinate moves on the best fixed support. Exact verification follows each fit.
import widths as W
import itertools, json
from fractions import Fraction as F
from pathlib import Path
import sys
start=tuple(map(F,['29/10','29/10','43/10','21/5','29/20']))
P=W.compute(start)
vals=[]
for omit in itertools.combinations(range(W.N),2):
 r=W.optimize(P,[i for i in range(W.N) if i not in omit])
 r['params']=[str(v) for v in start]; vals.append(r)
best=min(vals,key=lambda r:r['value'])
print('best 14 at start',best['omitted'],best['value'],flush=True)
omit=[W.secs.index(v) for v in best['omitted']]
seen=[]
def calc(params):
 P=W.compute(tuple(params)); r=W.optimize(P,[i for i in range(W.N) if i not in omit])
 r['params']=[str(v) for v in params]; seen.append(r)
 print(r['params'],r['value'],r['passes'],flush=True)
 return r
par=list(start)
# New moves include the common longitudinal width.
for step in (F(1,20),F(1,50)):
 for j in range(5):
  r=[(best,par)]
  for sign in (-1,1):
   v=par[:];v[j]+=sign*step;r.append((calc(v),v))
  best,par=min(r,key=lambda x:x[0]['value'])
print('best14',best,flush=True)
Path(sys.argv[4]).write_text(json.dumps({'start_best14':min(vals,key=lambda r:r['value']),'search':seen,'best14':best},indent=1)+'\n')
