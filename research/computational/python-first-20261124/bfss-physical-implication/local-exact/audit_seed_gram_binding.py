"""Independent sparse dictionary seed contraction, manifest and exact G16 Gram.
No imports from the occupation engine or integration engine.
"""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations,product
from fractions import Fraction as F
import numpy as np,json,hashlib
D=Path(__file__).resolve().parent
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
seedp=D/'source_seed_integer.npz';assert blob(seedp.read_bytes())=='91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0'
s=np.load(seedp);m=list(map(int,s['masks']));r=list(map(int,s['real']));im=list(map(int,s['imag']));assert len(m)==len(set(m))==19136 and not any(im);assert sum(v*v for v in r)==8072064
# Gaussian integer pair action, implemented on dictionary by occupation bit parity.
# Each term in these skew generators is either real or pure imaginary.
seed=dict(zip(m,r));assert all(seed.values())
I=np.eye(2,dtype=np.int64);J=np.array([[0,1],[-1,0]],dtype=np.int64);X=np.array([[0,1],[1,0]],dtype=np.int64);Z=np.diag([1,-1]);words='JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII'.split();gamma=[]
for w in words:
 g=np.ones((1,1),dtype=np.int64)
 for c in w:g=np.kron(g,dict(I=I,J=J,X=X,Z=Z)[c])
 gamma.append(g)
assert all(np.array_equal(a.T,a) for a in gamma)
flips=[9,11,14,10,12,15,13,8,0];signs=[9,10,11,15,13,12,14,0,8]
assert all(int(gamma[k][i,j])==((-1)**((i&signs[k]).bit_count()) if j==i^flips[k] else 0) for k,i,j in product(range(9),range(16),range(16)))
assert all(np.array_equal(a@b+b@a,2*int(i==j)*np.eye(16,dtype=int)) for i,a in enumerate(gamma) for j,b in enumerate(gamma))
def action(mask,a,al):
 p=3*(al//2)+a;phase=al%2;sg=-1 if (mask&((1<<(p+phase))-1)).bit_count()%2 else 1
 return mask^(1<<p),sg,phase
# Compose directly, not by precomposed flip masks or shared C++.
def contract(terms,source):
 out=[defaultdict(int),defaultdict(int)]
 for a,al,b,be,c in terms:
  for mask,v in source.items():
   mid,s1,i1=action(mask,b,be);dest,s2,i2=action(mid,a,al);phase=i1+i2
   out[phase%2][dest]+=c*s1*s2*v*(-1 if phase==2 else 1)
 return sum(v*v for p in out for v in p.values())
checks={}
for a,b in combinations(range(3),2):
 terms=[(a,i,b,i,1) for i in range(16)];checks[f'color{a}{b}']=contract(terms,seed)
for i,j in combinations(range(9),2):
 g=gamma[i]@gamma[j];terms=[(a,int(al),a,int(be),int(g[al,be])) for al,be in zip(*np.nonzero(g)) for a in range(3)];checks[f'spin{i}{j}']=contract(terms,seed)
assert len(checks)==39 and not any(checks.values())
damaged=dict(seed);damaged[1]=damaged.get(1,0)+1;neg=contract([(0,i,1,i,1) for i in range(16)],damaged);assert neg>0
# Exact source G2 four-plane coefficient Gram. Multiply all rows by 112=LCM(16,56).
A=[]
for k in range(9):
 mat=np.zeros((16,16),dtype=np.int64)
 for i,j in [(0,1),(2,3),(4,5),(6,7)]:
  if k==i:mat+=7*gamma[j]
  elif k==j:mat-=7*gamma[i]
  else:mat+=2*gamma[k]@gamma[i]@gamma[j]
 A.append(mat)
# Half CAR norm conversion, including all cross terms.
gram=[[F(int(np.sum(a*b)),2*112**2) for b in A] for a in A]
assert all(gram[i][j]==(F(61 if i<8 else 16,1568) if i==j else 0) for i,j in product(range(9),repeat=2))
assert sum(gram[i][i] for i in range(9))/9==F(1,28)
# Compare all frozen integer trial rows to their actual literal manifest fields.
p=D.parent/'LITERAL_FIXED52_TRIAL_001.json';assert blob(p.read_bytes())=='1737fd8df46d561530ccc7b8cd3d7f3bc223148d';manifest=json.loads(p.read_bytes());trial=D/'trial.tsv';assert blob(trial.read_bytes())=='60ca782cdfe19aea5ed5e13f9ad67575cf2de5e9'
expected=[tuple(map(str,[r['label'],r['width'],r['degree'],r['seed'],r['power'],*r['exponents'],r['coefficient']])) for r in manifest['rows']];assert [tuple(l.split()) for l in trial.read_text().splitlines()]==expected
assert all(row['degree']==row['power']+(0 if row['seed']=='S' else 3)+2*sum((i+1)*e for i,e in enumerate(row['exponents'])) for row in manifest['rows'])
report={'scope':'Independent direct sparse seed action, exact four-plane G2 Gram and frozen manifest binding; no native theorem or occupation witness rerun','seed_blob':blob(seedp.read_bytes()),'seed_norm_sq':8072064,'seed_support':len(seed),'seed_residual_norms_squared':checks,'seed_negative_control_norm_sq':neg,'source_gamma_entry_checks':2304,'gamma_car_checks':81,'gamma_symmetric_checks':9,'g16_gram_checks':81,'g16_diagonal':[str(gram[i][i]) for i in range(9)],'g16_average':str(sum(gram[i][i] for i in range(9))/9),'manifest_blob':blob(p.read_bytes()),'trial_blob':blob(trial.read_bytes()),'trial_rows_exact':len(expected)}
(D/'audit_seed_gram_binding.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2),flush=True)
