"""Round the changed-width candidate to small coefficients and a simple rational scale."""
import widths as W
from fractions import Fraction as F
import json,sys
from pathlib import Path
W.newcalc=W.newcalc.replace("B['H']+=vh;B['aux']+=va;parts[kind,left,right]+=va",
    "B['H']+=vh;B['aux']+=va;parts[kind,left,right]+=va;parts['H'+kind,left,right]+=vh")
out=[]
for candidate in json.load(open(sys.argv[3]))['search']:
 par=tuple(map(F,candidate['params']))
 # Only one simple two-width modification and the best parity-dependent modification.
 if par not in (tuple(map(F,['29/10','29/10','43/10','43/10','29/20'])),
                tuple(map(F,['29/10','29/10','43/10','21/5','29/20']))):continue
 P=W.compute(par); parts=W.g['parts']
 for k in ('HK','HL','HB'):P[k]=[[(parts[k,l,r]+parts[k,r,l])/2 for r in W.secs] for l in W.secs]
 c=list(map(F,candidate['co']))
 for den in (100,1000,10000,100000,1000000,100000000):
  co=[F(round(x*den),den) for x in c]
  v={k:W.quad(x,co) for k,x in P.items()}
  assert v['M']>0
  for s in (F(1), F(499,500), F(399,400), F(997,1000),F(998,1000), F(999,1000)):
   t=s**3
   A=(v['K']+t*v['L']+t*t*v['B'])/v['M']
   H=(v['HK']+t*v['HL']+t*t*v['HB'])/(s*s*v['M'])
   assert H>=0 and A>=0
   q=A+H/16
   out.append({'params':candidate['params'],'s':str(s),'co':[str(x) for x in co],'den':den,'q_delta':str(q),'q_float':float(q),'overlap_floor':str(1-F(66,25)*q),'overlap_float':float(1-F(66,25)*q),'passes':q<F(25,66)})
assert any(r['passes'] for r in out)
for par in sorted(set(tuple(r['params']) for r in out)):
 print('params',par,flush=True)
 for den in (100,1000,10000,100000,1000000,100000000):
  x=min((r for r in out if tuple(r['params'])==par and r['den']==den),key=lambda r:r['q_float'])
  print(den,x['s'],x['q_float'],x['passes'],flush=True)
Path(sys.argv[4]).write_text(json.dumps(out,indent=1)+'\n')
