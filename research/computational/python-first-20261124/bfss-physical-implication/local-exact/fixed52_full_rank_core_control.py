"""Exact degree 7/8 source control; usage: script EXTRACTED_ROOT TAG COORD.
Independent NumPy occupation action, literal ordered tensor and derivative.
No archived executable kernels. Tau/beta are directional checks.
"""
import hashlib,itertools as it,json,sys
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path(sys.argv[1]);d=root/'replay';tag=sys.argv[2];coord=tuple(map(int,sys.argv[3]));x=np.zeros((3,9),np.int64);x[range(3),range(3)]=list(map(int,tag));e=np.zeros_like(x);e[coord]=1
P=list(it.product(range(3),range(9)));N=8072064
pauli={'I':np.eye(2,dtype=np.int64),'X':np.array([[0,1],[1,0]]),'Z':np.diag([1,-1]),'J':np.array([[0,1],[-1,0]])};g=[]
for word in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']:
 a=np.ones((1,1),np.int64)
 for c in word:a=np.kron(a,pauli[c])
 g.append(a)
assert all(np.array_equal(g[i]@g[j]+g[j]@g[i],2*(i==j)*np.eye(16,dtype=np.int64)) for i,j in it.product(range(9),repeat=2))
b=(d/'source_seed_integer.npz').read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0'
f=np.load(d/'source_seed_integer.npz');idx=np.argsort(f['masks']);seed=tuple(f[k][idx].astype(np.int64) for k in ['masks','real','imag']);assert len(seed[0])==19136 and sum(int(z)**2 for a in seed[1:] for z in a)==N
zero=tuple(np.empty(0,np.int64) for _ in range(3));R=np.zeros(1<<24,np.int64);I=np.zeros_like(R);seen=np.zeros(1<<24,dtype=bool);par=np.array([(-1)**j.bit_count() for j in range(256)],np.int64);stats=dict(calls=0,max_bound=0,max_support=0)
def bound(v):return max(int(np.max(np.abs(a),initial=0)) for a in v[1:])
def check(b):
 assert b<2**62,('overflow guard',b);stats['max_bound']=max(b,stats['max_bound']);stats['calls']+=1
def finish():
 m=np.flatnonzero(seen);seen[m]=False;nz=(R[m]!=0)|(I[m]!=0);m=m[nz];v=m,R[m],I[m];R[m]=0;I[m]=0;stats['max_support']=max(len(m),stats['max_support']);return v
def lin(*terms):
 check(sum(abs(int(c))*bound(v) for c,v in terms))
 for c,(m,r,i) in terms:
  if c:R[m]+=int(c)*r;I[m]+=int(c)*i;seen[m]=True
 return finish()
def toggle(v,a,b):
 m,r,i=v;k=3*(b//2)+a;o=b%2;l=m&((1<<(k+o))-1);s=par[l&255]*par[(l>>8)&255]*par[(l>>16)&255]
 return m^(1<<k),(-s*i if o else s*r),(s*r if o else s*i)
def bil(a,b,G,phase=0):return [(int(G[j,k]),phase,a,int(j),b,int(k)) for j,k in zip(*np.nonzero(G))]
def combine(terms):return [(int(c)*v,p,a,j,b,k) for c,op in terms if c for v,p,a,j,b,k in op]
def apply(op,v):
 check(bound(v)*sum(abs(c) for c,*_ in op))
 for c,p,a,j,b,k in op:
  m,r,i=toggle(toggle(v,b,k),a,j)
  if p:r,i=-i,r
  R[m]+=c*r;I[m]+=c*i;seen[m]=True
 return finish()
K={(a,i):bil((a+1)%3,(a+2)%3,g[i],1) for a,i in P}
def Z(X):return combine((X[a,i],K[a,i]) for a,i in P)
def L(X):return [Z(X)]+[combine([(X[a,i],K[b,i]) for i in range(9)]+[(-X[b,i],K[a,i]) for i in range(9)]) for a,b in it.combinations(range(3),2)]
def outer(A,B,C):return np.einsum('ai,bj,ck->abcijk',A,B,C)
def sym(U):return sum(U.transpose(p+(3,4,5)) for p in it.permutations(range(3)))
def tr(U):
 E=np.eye(U.shape[0],dtype=np.int64);t=np.einsum('aac...->c...',U)
 return np.einsum('ab,c...->abc...',E,t)+np.einsum('ac,b...->abc...',E,t)+np.einsum('bc,a...->abc...',E,t)
def tensor(U):return tr((5*U-tr(U)).transpose(3,4,5,0,1,2)).transpose(3,4,5,0,1,2)
first={p:apply(K[p],seed) for p in P}
def H3(T):
 out=[]
 for a,i in P:
  mid=[]
  for b,j in P:
   terms=[(int(T[a,b,c,i,j,k]),first[c,k]) for c,k in P if T[a,b,c,i,j,k]]
   if terms:mid.append((1,apply(K[b,j],lin(*terms))))
  if mid:out.append((1,apply(K[a,i],lin(*mid))))
 return lin(*out)
z=Z(x);dz=Z(e);ls=L(x);ds=L(e);w=apply(z,seed);dw=apply(dz,seed)
s=int(np.sum(x*x));sd=2*int(np.sum(x*e));u=sum(int((x[a]@x[a])*(x[b]@x[b])-(x[a]@x[b])**2) for a,b in it.combinations(range(3),2));ud=sum(2*int((e[a]@x[a])*(x[b]@x[b])+(e[b]@x[b])*(x[a]@x[a])-(x[a]@x[b])*((e[a]@x[b])+(x[a]@e[b]))) for a,b in it.combinations(range(3),2))
T=tensor(sym(outer(x,x,x)));DT=tensor(sym(outer(e,x,x)+outer(x,e,x)+outer(x,x,e)));h=H3(T);dh=H3(DT);print('H3',len(h[0]),len(dh[0]),stats,file=sys.stderr,flush=True)
# Degree d cores have denominator 330*2^(d/2)*sqrt(N).
phi=lin((660*160*s,w),*[(-660,apply(l,apply(l,w))) for l in ls]);dp=lin((660*160*sd,w),(660*160*s,dw),*[(-660,v) for l,k in zip(ls,ds) for v in (apply(k,apply(l,w)),apply(l,apply(k,w)),apply(l,apply(l,dw)))])
rows=[r for r in json.loads((root/'LITERAL_FIXED52_TRIAL_001.json').read_text())['rows'] if r['degree'] in (7,8)];V={('S',0):lin((330,seed)),('Phi',0):phi,('H3',0):h};D={('S',0):zero,('Phi',0):dp,('H3',0):dh}
for f in ('S','Phi','H3'):
 for p in range(max(r['power'] for r in rows if r['seed']==f)):
  k=f,p;V[f,p+1]=apply(z,V[k]);D[f,p+1]=lin((1,apply(dz,V[k])),(1,apply(z,D[k])))
print('powers',stats,file=sys.stderr,flush=True)
keys=sorted({f"{r['width']},{r['degree']}" for r in rows})
def group(key,op=None,derivative=False,omit=False):
 terms=[]
 for r in rows:
  if f"{r['width']},{r['degree']}"!=key or (omit and r['seed']=='H3'):continue
  k=r['seed'],r['power'];degree=r['power']+(0 if r['seed']=='S' else 3);c=int(r['coefficient'])*2**(4-degree//2);a,b,det=r['exponents'];assert det==0
  q=s**a*u**b;dq=(a*s**(a-1)*sd*u**b if a else 0)+(b*s**a*u**(b-1)*ud if b else 0)
  for c,v in ([(c*q,D[k]),(c*dq,V[k])] if derivative else [(c*q,V[k])]):
   if c and len(v[0]):
    if op is None:terms.append((c,v))
    else:
     # Exact common-content factor, propagated to arbitrary-precision group coefficient.
     factor=int(np.gcd(np.gcd.reduce(v[1]),np.gcd.reduce(v[2])))
     assert factor>0
     reduced=(v[0],v[1]//factor,v[2]//factor)
     terms.append((c*factor,apply(op,reduced)))
 m=np.unique(np.concatenate([v[0] for _,v in terms]));re=np.zeros(len(m),object);im=re.copy()
 for c,(n,r,i) in terms:
  at=np.searchsorted(m,n);re[at]+=c*r.astype(object);im[at]+=c*i.astype(object)
 nz=(re!=0)|(im!=0);return m[nz],re[nz],im[nz]
a,i=coord;B2=combine((x[c,j],bil(c,a,g[j]@g[i])) for c,j in P if (c,j)!=(a,i));cv=[]
for c,i in P:
 if not x[c,i]:continue
 for j,k in it.combinations(range(9),2):
  for a in range(3):
   cross=int(x[(a+1)%3,j]*x[(a+2)%3,k]-x[(a+2)%3,j]*x[(a+1)%3,k])
   if cross:cv+=combine([(int(x[c,i])*cross,bil(c,a,g[i]@g[j]@g[k],1))])
G={k:group(k) for k in keys};DG={k:group(k,derivative=True) for k in keys};BG={k:group(k,B2) for k in keys};Y={k:group(k,z) for k in keys};CV={k:group(k,cv) for k in keys}
print('groups',stats,file=sys.stderr,flush=True)
def dot(A,B):
 _,a,b=np.intersect1d(A[0],B[0],assume_unique=True,return_indices=True);return int(sum(A[1][a]*B[1][b]+A[2][a]*B[2][b])),int(sum(A[1][a]*B[2][b]-A[2][a]*B[1][b]))
def val(A,B,k,l,shift=0,scale=F(1)):
 r,i=dot(A[k],B[l]);assert i==0,(k,l,i);p,q=int(k.split(',')[1]),int(l.split(',')[1]);
 if (p+q+shift)%2:assert r==0;return F(0)
 return F(r,330**2*256*N*(2 if shift else 1+p%2))*scale
static=json.loads((d/f'canonical_{tag}_static.json').read_text());raw=json.loads((d/f'full_{tag}_{coord[0]}{coord[1]}.json').read_text());can=json.loads((d/f'canonical_{tag}_{coord[0]}{coord[1]}.json').read_text());symidx={tuple(p):n for n,p in enumerate(static['sym'])};rawstatic=json.loads((d/f'full_{tag}_static.json').read_text());rsym={tuple(p):n for n,p in enumerate(rawstatic['sym'])};order={tuple(p):n for n,p in enumerate(rawstatic['ordered'])};corder={tuple(p):n for n,p in enumerate(can['ordered'])}
checks={k:0 for k in ('mass','y','v','tau','nu','beta','t')};nonzero=checks.copy();records=[]
def cmp(name,k,l,value,target):
 assert value==F(target),(name,k,l,str(value),target);checks[name]+=1;nonzero[name]+=int(value!=0);records.append(dict(kind=name,left=k,right=l,exact=str(value)))
for k,l in it.combinations_with_replacement(keys,2):
 for name,v in [('mass',val(G,G,k,l)),('y',val(G,Y,k,l,1)),('v',val(G,CV,k,l,1))]:cmp(name,k,l,v,static[name][symidx[k,l]])
 cmp('tau',k,l,val(DG,DG,k,l),raw['tau'][rsym[k,l]])
for k,l in it.product(keys,repeat=2):
 cmp('nu',k,l,val(G,DG,k,l),can['nu'][corder[k,l]]);cmp('beta',k,l,val(BG,DG,k,l,scale=F(-1,2)),raw['beta'][order[k,l]])
 if coord[0]==coord[1]:cmp('t',k,l,val(G,BG,k,l,scale=F(int(x[coord]),2)),can['t'][corder[k,l]])
noH=group('0,7',omit=True);assert dot(noH,noH)!=dot(G['0,7'],G['0,7']);assert nonzero['beta']>0
print(json.dumps(dict(scope='Independent degree 7/8 sections; directional derivative comparisons, not full global source certification',fixture=tag,coordinate=coord,sections=keys,rows=len(rows),h3_support=len(h[0]),h3_derivative_support=len(dh[0]),tensor_nonzero=int(np.count_nonzero(T)),derivative_tensor_nonzero=int(np.count_nonzero(DT)),checks=checks,nonzero_checks=nonzero,negative_controls={'omit_h3_changes_mass':True,'beta_sign_flip_detected':True},stats=stats,records=records),indent=2))
