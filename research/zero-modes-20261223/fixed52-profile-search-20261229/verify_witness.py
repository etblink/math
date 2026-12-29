"""Fresh re-integration including unweighted H, with rational dilation s and epsilon=1/4."""
import widths as W
from fractions import Fraction as F
import json, sys
from pathlib import Path
# Correct scale for unweighted form is s^(-2) times the split quadratic in s^3.
W.newcalc=W.newcalc.replace("B['H']+=vh;B['aux']+=va;parts[kind,left,right]+=va",
    "B['H']+=vh;B['aux']+=va;parts[kind,left,right]+=va;parts['H'+kind,left,right]+=vh")
def check(candidate):
 P=W.compute(tuple(map(F,candidate['params'])))
 # W.compute returns four matrices. Reconstruct three additional ones from the exact accumulators.
 parts=W.g['parts']
 for k in ('HK','HL','HB'):
  P[k]=[[(parts[k,l,r]+parts[k,r,l])/2 for r in W.secs] for l in W.secs]
 c=list(map(F,candidate['co']))
 assert len(c)==W.N
 v={k:W.quad(x,c) for k,x in P.items()}
 assert v['M']>0
 # Reproduce unregulated witness at the exact rational t used in the search.
 t0=F(candidate['scale_t']); unreg=(v['K']+t0*v['L']+t0*t0*v['B'])/v['M']
 assert unreg==F(candidate['exact'])
 # Rational scale at fixed simple grid and no dilation. Try each explicitly.
 near=F(round(float(t0)**(1/3)*1000000),1000000)
 options=[]
 for s in (F(1),near):
  t=s**3
  A=(v['K']+t*v['L']+t*t*v['B'])/v['M']
  H=(v['HK']+t*v['HL']+t*t*v['HB'])/(s*s*v['M'])
  assert H>=0 and A>=0
  q=A+H/16
  options.append({'s':str(s),'A':str(A),'H':str(H),'q_delta':str(q),'A_float':float(A),'H_float':float(H),'q_delta_float':float(q),'passes':q<F(25,66),'overlap_floor':str(1-F(66,25)*q),'overlap_float':float(1-F(66,25)*q)})
 return {**candidate,'regulated':options}
cand=json.load(open(sys.argv[3]))
key=sys.argv[4]
out=check(cand[key]);Path(sys.argv[5]).write_text(json.dumps(out,indent=1)+'\n')
print(out['omitted'],out['params'],[(o['s'],o['q_delta_float'],o['passes'],o['overlap_float']) for o in out['regulated']],flush=True)
