"""Full fixed trial at an integer diagonal fixture; exact bounded primitive actions and limb dot products."""
from local_beta_sparse import *
ld=ct.CDLL(str(D/'limb_dot.so'));ld.limb_dot.argtypes=[ptr,ptr,ptr,ii,ii,ptr,ptr,ptr,ii,ii,ptr];ld.limb_dot.restype=None
BASE=1<<30

def pack(V):
 m,r,i=V;bits=max(max((abs(int(x)).bit_length() for x in r),default=0),max((abs(int(x)).bit_length() for x in i),default=0));n=max(1,(bits+29)//30);assert n<=16 and len(m)<=1<<24
 def digits(x):
  s=np.where(x<0,-1,1).astype(np.int32);a=np.abs(x);out=np.empty((len(x),n),np.int32)
  for k in range(n):out[:,k]=np.asarray(a%BASE,dtype=np.int32)*s;a=a//BASE
  assert not np.any(a);return out
 return m,digits(r),digits(i),n

def ldot(A,B):
 m,r,i,na=A;n,s,t,nb=B;out=np.empty(4*(na+nb-1),np.uint64)
 ld.limb_dot(m.ctypes.data,r.ctypes.data,i.ctypes.data,len(m),na,n.ctypes.data,s.ctypes.data,t.ctypes.data,len(n),nb,out.ctypes.data)
 def decode(lo,hi):
  z=int(lo)+(int(hi)<<64);return z-(1<<128) if z>>127 else z
 a=b=0
 for k in range(na+nb-2,-1,-1):a=a*BASE+decode(*out[4*k:4*k+2]);b=b*BASE+decode(*out[4*k+2:4*k+4])
 return a,b

def group_at(rows,V,x,A=None,coord=None):
 diag=list(map(int,np.diag(x)));g=[v*v for v in diag];inv=[sum(g),g[0]*g[1]+g[0]*g[2]+g[1]*g[2],math.prod(g)]
 dInv=[0,0,0]
 if coord and coord[0]==coord[1]:
  a=coord[0];dInv=[2*diag[a],2*diag[a]*(inv[0]-g[a]),2*diag[a]*g[(a+1)%3]*g[(a+2)%3]]
 def mon(e):return math.prod(x**y for x,y in zip(inv,e))
 def dm(e):return sum(n*dInv[i]*mon(tuple(x-(i==j) for j,x in enumerate(e))) for i,n in enumerate(e) if n)
 parts={}
 for _,id,key,e,c in rows:
  f,p=key;degree=p+(0 if f=='S' else 3);sc=c*2**(4-degree//2)
  terms=[(sc*mon(e)*V[key][1],V[key][0])] if A is None else [(sc*mon(e)*A[key][1],A[key][0]),(sc*dm(e)*V[key][1],V[key][0])]
  parts.setdefault(id,[]).extend((c,v) for c,v in terms if c and len(v[0]))
 out={}
 for id,vs in parts.items():
  if not vs:out[id]=(np.empty(0,np.int32),np.empty(0,object),np.empty(0,object));continue
  masks=np.unique(np.concatenate([v[0] for _,v in vs]));r=np.zeros(len(masks),object);i=r.copy()
  for c,v in vs:
   j=np.searchsorted(masks,v[0]);r[j]+=v[1].astype(object)*c;i[j]+=v[2].astype(object)*c
  k=(r!=0)|(i!=0);out[id]=masks[k],r[k],i[k]
 return out

def val(A,B,k,l,shift=0,scale=F(1)):
 r,i=ldot(A[k],B[l]);assert i==0,(k,l,'imaginary',i);d,e=k[1],l[1]
 if (d+e+shift)%2:assert r==0,(k,l,'parity',r);return F(0)
 return F(r,330**2*256*N*(2 if shift else 1+d%2))*scale

def cv(x):
 return ops(*[(int(x[c,i])*(int(x[(a+1)%3,j])*int(x[(a+2)%3,k])-int(x[(a+2)%3,j])*int(x[(a+1)%3,k])),bil(c,a,gamma[i]@gamma[j]@gamma[k],1j)) for c,i in P for j,k in it.combinations(range(9),2) for a in range(3) if x[c,i]])

def fixture(diag,coords):
 x=np.pad(np.diag(diag),((0,0),(0,6)));t0=time.monotonic();tag=''.join(map(str,diag));h=H3(x);print('H3',time.monotonic()-t0,flush=True);rows=rows_load();active=sorted(set(r[2] for r in rows));V=build(x,h);print('build',time.monotonic()-t0,flush=True);G=group_at(rows,V,x);keys=sorted(G);S={k:pack(v) for k,v in G.items()};assert len(keys)==16;print('pack',time.monotonic()-t0,flush=True)
 sym=[(k,l) for j,k in enumerate(keys) for l in keys[j:]];ordered=list(it.product(keys,repeat=2));labels=lambda ks:[[f'{k[0]},{k[1]}',f'{l[0]},{l[1]}'] for k,l in ks]
 if not (D/f'full_{tag}_static.json').exists():
  for k in keys:assert ldot(S[k],S[k])==dot(G[k],G[k])
  print('self',time.monotonic()-t0,flush=True)
  # Hermitian Y and CV insertion: operator applied to primitive core vectors, then frozen combination.
  Y={k:pack(v) for k,v in group_at(rows,{k:times(V[k],Z(x)) for k in active},x).items()}
  print('Y',time.monotonic()-t0,flush=True)
  C={k:pack(v) for k,v in group_at(rows,{k:times(V[k],cv(x)) for k in active},x).items()}
  print('CV',time.monotonic()-t0,flush=True)
  static=dict(diag=diag,sym=labels(sym),ordered=labels(ordered),mass=[fmt(val(S,S,k,l)) for k,l in sym],y=[fmt(val(S,Y,k,l,1)) for k,l in sym],v=[fmt(val(S,C,k,l,1)) for k,l in sym],limb_self_checks=16,stats=dict(stats));(D/f'full_{tag}_static.json').write_text(json.dumps(static)+'\n');print('static',tag,time.monotonic()-t0,flush=True);del Y,C
 else:print("static already exists; not recomputed",tag,flush=True)
 del G
 for coord in coords:
  t=time.monotonic();a,i=coord;can_tangent=a!=i and ((i==3 and diag[a]!=0) or (i<3 and diag[a]**2!=diag[i]**2))
  if can_tangent:A=tangent(x,V,coord,active)
  else:A=derivatives(x,V,coord,H3(x,coord))
  DG={k:pack(v) for k,v in group_at(rows,V,x,A,coord).items()};BG={k:pack(v) for k,v in group_at(rows,{k:times(V[k],B2(x,a,i)) for k in active},x).items()}
  out=dict(diag=diag,coord=coord,route='tangent' if can_tangent else 'literal',nu=[fmt(val(S,DG,k,l)) for k,l in ordered],tau=[fmt(val(DG,DG,k,l)) for k,l in sym],beta=[fmt(val(BG,DG,k,l,scale=F(-1,2))) for k,l in ordered],t=[fmt(val(S,BG,k,l,scale=F(diag[a],2))) for k,l in ordered] if a==i else [],stats=dict(stats),seconds=time.monotonic()-t)
  k=''.join(map(str,coord));(D/f'full_{tag}_{k}.json').write_text(json.dumps(out)+'\n');print('direction',tag,k,time.monotonic()-t,flush=True)
if __name__=='__main__':fixture(list(map(int,sys.argv[1])),[tuple(map(int,s)) for s in sys.argv[2:]])
