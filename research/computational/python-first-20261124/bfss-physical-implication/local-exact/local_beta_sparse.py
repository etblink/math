"""Independent local exact section contractions. Integer occupation kernels use pinned archive C++ ABI, bounded int64; group sums and dots use Python integers."""
import numpy as np, itertools as it, ctypes as ct, math, hashlib, json, sys, time
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
D=Path(__file__).parent
N=8072064; SCALE=330; dim=1<<24
lib=ct.CDLL(str(D/'exact_kernels.so')); ptr=ct.c_void_p; ii=ct.c_int
lib.apply.argtypes=[ptr,ptr,ptr,ii,ptr,ptr,ptr,ptr,ii,ptr,ptr,ptr,ptr,ptr,ii];lib.apply.restype=ii
sr=np.zeros(dim,np.int64);si=np.zeros_like(sr);om=np.empty(dim,np.int32);orr=np.empty_like(sr);oi=np.empty_like(sr)
zero=(np.empty(0,np.int32),np.empty(0,np.int64),np.empty(0,np.int64))
stats={'actions':0,'max_bound':0,'combines':0,'reductions':0}
def mx(v):return int(max(np.max(abs(v[1]),initial=0),np.max(abs(v[2]),initial=0)))
def check_bound(n):
 assert n<2**62,('unsafe integer bound',n)
 stats['max_bound']=max(stats['max_bound'],n)
def arg(v):return [x.ctypes.data for x in v]+[len(v[0])]
sparse=ct.CDLL(str(D/'sparse_kernels.so'));sparse.accum.argtypes=[ptr,ptr,ptr,ii,ptr,ptr,ptr,ptr,ii,ptr,ptr,ptr,ptr,ii];sparse.accum.restype=ii
sparse.finish.argtypes=[ptr,ptr,ptr,ptr,ii,ptr,ptr,ptr];sparse.finish.restype=ii
seen=np.zeros(dim,np.uint8);touched=np.empty(dim,np.int32)
def accum(T,V,count):
 if not T or not len(V[0]):return count
 f,p,r,i=[np.array(z,dtype=t) for z,t in zip(zip(*T),[np.int32,np.int32,np.int64,np.int64])]
 return sparse.accum(*arg(V),f.ctypes.data,p.ctypes.data,r.ctypes.data,i.ctypes.data,len(T),sr.ctypes.data,si.ctypes.data,seen.ctypes.data,touched.ctypes.data,count)
def finish(count):
 n=sparse.finish(sr.ctypes.data,si.ctypes.data,seen.ctypes.data,touched.ctypes.data,count,om.ctypes.data,orr.ctypes.data,oi.ctypes.data)
 return om[:n].copy(),orr[:n].copy(),oi[:n].copy()
def lin(*terms):
 terms=[(int(c),v) for c,v in terms if c and len(v[0])];check_bound(sum(abs(c)*mx(v) for c,v in terms));stats['combines']+=1
 count=0
 for c,v in terms:count=accum([(0,0,c,0)],v,count)
 return finish(count)
# Operator term (flip, parity mask, real, imaginary). Compose literal Majoranas right to left.
def majorana(a,alpha):
 p=3*(alpha//2)+a; u=alpha%2;return (1<<p,(1<<(p+u))-1,1j if u else 1)
def bil(a,b,G,phase=1):
 out=[]
 for al,be in zip(*np.nonzero(G)):
  p,pa,v=majorana(a,int(al));q,pb,w=majorana(b,int(be));sg=-1 if (pa&q).bit_count()%2 else 1;c=phase*int(G[al,be])*v*w*sg
  out.append((p^q,pa^pb,int(c.real),int(c.imag)))
 return out
def ops(*parts):
 acc={}
 for c,T in parts:
  if c:
   for f,p,r,i in T:
    a,b=acc.get((f,p),(0,0));acc[f,p]=(a+c*r,b+c*i)
 return [(f,p,r,i) for (f,p),(r,i) in acc.items() if r or i]
def apply(T,V):
 if not T or not len(V[0]):return zero
 check_bound(mx(V)*sum(abs(r)+abs(i) for f,p,r,i in T));stats['actions']+=1
 return finish(accum(T,V,0))
def primitive(v,f=1):
 g=int(np.gcd(np.gcd.reduce(abs(v[1]),initial=0),np.gcd.reduce(abs(v[2]),initial=0))) or 1
 if g>1:stats['reductions']+=1;v=(v[0],v[1]//g,v[2]//g)
 return v,int(f)*g
def pauli(w):
 m=np.ones((1,1),int);I=np.eye(2,dtype=int);X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);J=np.array([[0,1],[-1,0]])
 for c in w:m=np.kron(m,dict(I=I,X=X,Z=Z,J=J)[c])
 return m
gamma=np.array([pauli(w) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]);assert all(np.array_equal(gamma[i]@gamma[j]+gamma[j]@gamma[i],2*(i==j)*np.eye(16,dtype=int)) for i,j in it.product(range(9),repeat=2))
P=list(it.product(range(3),range(9)));K=[bil((a+1)%3,(a+2)%3,gamma[i],1j) for a,i in P]
seedpath=D/'source_seed_integer.npz';raw=seedpath.read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0'
f=np.load(seedpath);seed=(f['masks'].astype(np.int32),f['real'].astype(np.int64),f['imag'].astype(np.int64));assert len(seed[0])==19136 and int(seed[1]@seed[1]+seed[2]@seed[2])==N

def make_tensor(x,coord=None):
 @lru_cache(None)
 def u(a,b,c,i,j,k):
  z=0
  for A,B,C in [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]:
   if coord is None:z+=int(x[A,i]*x[B,j]*x[C,k])
   else:z+=int(((A,i)==coord)*x[B,j]*x[C,k]+x[A,i]*((B,j)==coord)*x[C,k]+x[A,i]*x[B,j]*((C,k)==coord))
  return z
 def trc(c,i,j,k):return sum(u(a,a,c,i,j,k) for a in range(3))
 @lru_cache(None)
 def f(a,b,c,i,j,k):return 5*u(a,b,c,i,j,k)-(a==b)*trc(c,i,j,k)-(a==c)*trc(b,i,j,k)-(b==c)*trc(a,i,j,k)
 @lru_cache(None)
 def tr(a,b,c,k):return sum(f(a,b,c,i,i,k) for i in range(9))
 T={}
 for p,(a,i) in enumerate(P):
  qs={}
  for q,(b,j) in enumerate(P):
   rs=[]
   for r,(c,k) in enumerate(P):
    v=(i==j)*tr(a,b,c,k)+(i==k)*tr(a,b,c,j)+(j==k)*tr(a,b,c,i)
    if v:rs.append((int(v),r))
   if rs:qs[q]=rs
  if qs:T[p]=qs
 return T

def H3(x,coord=None):
 T=make_tensor(x,coord);first=[apply(k,seed) for k in K];outer=[]
 for p,qs in T.items():
  count=0;bound=0
  for q,rs in qs.items():
   for c,r in rs:
    op=ops((c,K[q]));bound+=mx(first[r])*sum(abs(re)+abs(im) for _,_,re,im in op);check_bound(bound);count=accum(op,first[r],count);stats['actions']+=1
  outer.append((1,apply(K[p],finish(count))))
 return lin(*outer)
def Z(x):return ops(*[(int(x[a,i]),K[p]) for p,(a,i) in enumerate(P)])
def M(x,d,c):return ops(*[(int(x[d,i]),K[9*c+i]) for i in range(9)])
def L(x):return [Z(x)]+[ops((1,M(x,d,c)),(-1,M(x,c,d))) for d,c in it.combinations(range(3),2)]
def phi(x):
 w=apply(Z(x),seed);s=int((x*x).sum());return lin((320*SCALE*s,w),*[(-2*SCALE,apply(l,apply(l,w))) for l in L(x)])
def dphi(x,e):
 w=apply(Z(x),seed);dw=apply(Z(e),seed);s=int((x*x).sum());xd=int((x*e).sum());parts=[(640*SCALE*xd,w),(320*SCALE*s,dw)]
 for l,h in zip(L(x),L(e)):parts += [(-2*SCALE,apply(h,apply(l,w))),(-2*SCALE,apply(l,apply(h,w))),(-2*SCALE,apply(l,apply(l,dw)))]
 return lin(*parts)
def times(v,t):return primitive(apply(t,v[0]),v[1])
def add(v,w):
 a,b=v[1],w[1];g=math.gcd(a,b);return primitive(lin((a//g,v[0]),(b//g,w[0])),g)

def build(x,h):
 z=Z(x);V={('S',0):primitive(seed,SCALE),('Phi',0):primitive(phi(x)),('H3',0):primitive(h)}
 for f,n in [('S',6),('Phi',5),('H3',5)]:
  for p in range(n):V[f,p+1]=times(V[f,p],z)
 return V

def derivatives(x,V,coord,h):
 a,i=coord;z=Z(x);dz=K[9*a+i];e=np.zeros_like(x);e[a,i]=1
 A={('S',0):(zero,1),('Phi',0):primitive(dphi(x,e)),('H3',0):primitive(h)}
 for f,n in [('S',6),('Phi',5),('H3',5)]:
  for p in range(n):A[f,p+1]=add(times(V[f,p],dz),times(A[f,p],z))
 return A

def tangent(x,V,coord,active):
 a,i=coord;lo,hi=sorted(coord);R=ops(*[(1,bil(c,c,gamma[lo]@gamma[hi])) for c in range(3)]);G=bil(lo,hi,np.eye(16,dtype=int));diag=np.diag(x);A={}
 for key in active:
  v,f=V[key]
  if i==3:w=apply(R,v);den=-8*int(diag[a])
  else:
   u,w0=map(int,[diag[lo],diag[hi]]);den=8*(w0*w0-u*u);w=lin((4*(w0 if a==lo else u),apply(G,v)),(u if a==lo else w0,apply(R,v)))
  sg=1 if den>0 else -1;den=abs(den);g=math.gcd(f,den);q=den//g;assert np.all(w[1]%q==0) and np.all(w[2]%q==0);A[key]=primitive((w[0],sg*w[1]//q,sg*w[2]//q),f//g)
 return A

def B2(x,a,i):return ops(*[(int(x[c,j]),bil(c,a,gamma[j]@gamma[i])) for c,j in P if (c,j)!=(a,i)])

def rows_load():
 rows=[]
 for l in (D/'trial.tsv').read_text().splitlines():
  label,w,d,f,p,k,l,m,c=l.split();rows.append((int(label),(int(w),int(d)),(f,int(p)),(int(k),int(l),int(m)),int(c)))
 assert len(rows)==52
 return rows

def group(rows,V,A=None,coord=None):
 # First combine actual frozen scalar coefficient and content factors, then contract the group.
 diag=[1,2,3];inv=[14,49,36];dInv=([2*diag[coord[0]],2*diag[coord[0]]*(14-diag[coord[0]]**2),2*36//diag[coord[0]]] if coord and coord[0]==coord[1] else [0,0,0])
 def mon(e):return math.prod(x**y for x,y in zip(inv,e))
 def dm(e):return sum(n*dInv[i]*mon(tuple(x-(i==j) for j,x in enumerate(e))) for i,n in enumerate(e) if n)
 parts={}
 for _,id,key,e,c in rows:
  f,p=key;degree=p+(0 if f=='S' else 3);sc=c*2**(4-degree//2)
  if A is None:terms=[(sc*mon(e)*V[key][1],V[key][0])]
  else:terms=[(sc*mon(e)*A[key][1],A[key][0]),(sc*dm(e)*V[key][1],V[key][0])]
  parts.setdefault(id,[]).extend((c,v) for c,v in terms if c and len(v[0]))
 out={}
 for id,vs in parts.items():
  masks=np.unique(np.concatenate([v[0] for _,v in vs]));r=np.zeros(len(masks),object);i=r.copy()
  for c,v in vs:
   j=np.searchsorted(masks,v[0]);r[j]+=v[1].astype(object)*c;i[j]+=v[2].astype(object)*c
  k=(r!=0)|(i!=0);out[id]=masks[k],r[k],i[k]
 return out

def dot(A,B):
 _,a,b=np.intersect1d(A[0],B[0],assume_unique=True,return_indices=True);r=(A[1][a]*B[1][b]+A[2][a]*B[2][b]).sum();i=(A[1][a]*B[2][b]-A[2][a]*B[1][b]).sum();return int(r),int(i)
def fmt(f):return f'{f.numerator}/{f.denominator}'
def pair(A,B,k,l,scale):
 r,i=dot(A[k],B[l]);assert i==0;d,e=k[1],l[1]
 if (d+e)%2:assert r==0;return F(0)
 return F(r,330**2*256*N*(1+d%2))*scale

def main():
 x=np.pad(np.diag([1,2,3]),((0,0),(0,6)));t=time.monotonic();anchor=D/'h3_raw.npz'
 if anchor.exists():f=np.load(anchor);h=(f['m'],f['r'],f['i'])
 else:
  h=H3(x);assert len(h[0])==89088 and np.all(h[1]%6==0) and np.all(h[2]%6==0)
  np.savez_compressed(D/'rank3_vector.npz',masks=h[0],real=h[1]//6,imag=h[2]//6,denominator=55)
  raw=(D/'rank3_vector.npz').read_bytes();sha=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest();assert sha=='54fcedb9dadb9ea5d5c76bb3d10615943c877955',sha
  np.savez_compressed(anchor,m=h[0],r=h[1],i=h[2]);print('literal H3 anchor byte identity',sha,'seconds',time.monotonic()-t,flush=True)
 rows=[r for r in rows_load() if r[1][1] in (7,8)];active=sorted(set(r[2] for r in rows));V=build(x,h);print('core construction',time.monotonic()-t,stats,flush=True)
 for coord in map(lambda s:tuple(map(int,s)),sys.argv[1:]):
  t=time.monotonic();a,i=coord
  if a==i:
   dh=H3(x,coord);assert len(dh[0])==87840;norm=sum(int(v)**2 for v in dh[1])+sum(int(v)**2 for v in dh[2]);assert norm==[547498957555630080,1741174010365870080,6913765905876910080][a];A=derivatives(x,V,coord,dh)
  else:A=tangent(x,V,coord,active)
  BV={key:times(V[key],B2(x,a,i)) for key in active}
  DG=group(rows,V,A,coord);BG=group(rows,BV);keys=sorted(DG);beta=[];tau=[]
  for k in keys:
   for l in keys:beta.append(dict(left=f'{k[0]},{k[1]}',right=f'{l[0]},{l[1]}',value=fmt(pair(BG,DG,k,l,F(-1,2)))))
  for j,k in enumerate(keys):
   for l in keys[j:]:tau.append(dict(left=f'{k[0]},{k[1]}',right=f'{l[0]},{l[1]}',value=fmt(pair(DG,DG,k,l,F(1)))))
  rep=dict(diag=[1,2,3],coord=list(coord),beta=beta,tau=tau,stats=dict(stats),seconds=time.monotonic()-t);k=''.join(map(str,coord));(D/f'beta_{k}.json').write_text(json.dumps(rep,indent=2)+'\n');print('completed',k,rep['seconds'],flush=True)
if __name__=='__main__':main()
