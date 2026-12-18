"""Independent integer sparse-vector control of the literal fixed52 first jet.
Run with the extracted certificate root as argv[1]. No archived operator kernels.
This is a restricted source check, not a proof of the full scalar integrals.
"""
import json, hashlib, sys
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path(sys.argv[1]); d=root/'replay'
# Literal signed-permutation data from SU2RealGammaProbe.lean, blob b9b8192055c70f0d001d7982669b9823c55562ed.
perm=[[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],list(range(8,16))+list(range(8)),list(range(16))]
sign=[[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],[1]*16,[1]*8+[-1]*8]
# Check independently against archive Pauli words by bitwise tensor-entry multiplication.
words=['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']
def entry(word,i,j):
 v=1
 for n,c in enumerate(word):
  r=(i>>(3-n))&1; s=(j>>(3-n))&1
  v*= {'I':int(r==s),'X':int(r!=s),'Z':(1-2*r)*int(r==s),'J':(1-2*r)*int(r!=s)}[c]
 return v
assert all(entry(words[i],s,t)==(sign[i][s] if perm[i][s]==t else 0) for i in range(9) for s in range(16) for t in range(16))
raw=(d/'source_seed_integer.npz').read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0'
a=np.load(d/'source_seed_integer.npz'); v={int(m):(int(r),int(i)) for m,r,i in zip(a['masks'],a['real'],a['imag'])}; N=8072064
assert len(v)==19136 and sum(r*r+i*i for r,i in v.values())==N
# Each normalized Majorana t toggles one occupation and acquires the exact parity/phase.
def theta(v,a,b):
 k=3*(b//2)+a; odd=b%2; out={}
 for m,(r,i) in v.items():
  s=-1 if (m&((1<<(k+odd))-1)).bit_count()%2 else 1
  out[m^(1<<k)]=(-s*i,s*r) if odd else (s*r,s*i)
 return out

def acc(out,w,c=1,phase=0):
 for m,(r,i) in w.items():
  if phase==1:r,i=-i,r
  elif phase==-1:r,i=i,-r
  x,y=out.get(m,(0,0));out[m]=(x+c*r,y+c*i)

def clean(w):return {m:z for m,z in w.items() if z!=(0,0)}
def inner(u,w):
 r=i=0
 for m,(a,b) in u.items():
  c,e=w.get(m,(0,0));r+=a*c+b*e;i+=a*e-b*c
 return r,i

K={}
for a in range(3):
 for i in range(9):
  o={}
  for b in range(16):
   acc(o,theta(theta(v,(a+2)%3,perm[i][b]),(a+1)%3,b),sign[i][b],1)
  K[a,i]=clean(o)
# The qualified source anchor is before the factor i in K.
assert K[0,8].get(41728)==(0,-84)
manifest=json.loads((root/'LITERAL_FIXED52_TRIAL_001.json').read_text()); rows=[r for r in manifest['rows'] if r['degree']==1]
assert [(r['label'],r['width'],r['seed'],r['power'],r['exponents']) for r in rows]==[(1,0,'S',1,[0,0,0]),(425,1,'S',1,[0,0,0])]
c={str(r['width'])+',1':int(r['coefficient']) for r in rows}; C=sum(c.values());assert C==-867986944485942649421824
# At fixture (0,0,1), polynomial degree-one section is c K[2,2]/sqrt(2N).
# Its 27 derivatives are c K[a,i]/sqrt(2N); compare raw receipt contractions.
static=json.loads((d/'canonical_001_static.json').read_text()); agg=json.loads((d/'canonical_001_aggregate.json').read_text()); sym={tuple(p):n for n,p in enumerate(static['sym'])}; order={tuple(p):n for n,p in enumerate(agg['ordered'])}
checks={'mass':0,'tau':0,'nu':0}; tau=sum(inner(k,k)[0] for k in K.values()); m=inner(K[2,2],K[2,2])[0]
for l in c:
 for r in c:
  p=c[l]*c[r]; idx=sym[tuple(sorted((l,r)))]; j=order[l,r]
  assert F(p*m,2*N)==F(static['mass'][idx]);checks['mass']+=1
  assert F(p*tau,2*N)==F(agg['tau'][idx]);checks['tau']+=1
  for a in range(3):
   data=json.loads((d/f'canonical_001_{a}{a}.json').read_text()); re,im=inner(K[2,2],K[a,a]);assert im==0
   assert F(p*re,2*N)==F(data['nu'][j]);checks['nu']+=1
# At origin potential vanishes. Q_alpha = (-i C)/(2 sqrt N) sum gamma_i[a,b] t_{b,color} K_{color,i} seed.
# Do not use the integrated-by-parts expression for this pointwise charge value.
charge=[]
for alpha in range(16):
 o={}
 for a in range(3):
  for i in range(9):
   acc(o,theta(K[a,i],a,perm[i][alpha]),sign[i][alpha],-1)
 o=clean(o); n=inner(o,o)[0];charge.append({'alpha':alpha,'support':len(o),'stripped_norm_sq':str(n),'literal_norm_sq':str(F(C*C*n,4*N))})
# Flip one kinetic coefficient at alpha=0; the exact vanishing would no longer hold.
bad=theta(K[0,0],0,perm[0][0]);assert inner(bad,bad)[0]>0
# Negative control: reversing the outer Yukawa phase changes the qualified anchor.
wrong={}
for b in range(16):
 acc(wrong,theta(theta(v,2,b),1,b),sign[8][b],-1)
assert wrong[41728]!=(0,-84)
print(json.dumps({'scope':'Independent exact first-degree sector only; no global scalar source certification','gamma_entries':2304,'seed_support':len(v),'seed_norm_sq':N,'first_jet_coefficient':str(C),'anchor_K_0_8_41728':list(K[0,8][41728]),'negative_anchor_phase_control':True,'negative_kinetic_sign_control':True,'raw_contraction_comparisons':checks,'charge_origin_components':charge,'origin_charge_energy':str(sum(F(x['literal_norm_sq']) for x in charge)/16)},indent=2))
