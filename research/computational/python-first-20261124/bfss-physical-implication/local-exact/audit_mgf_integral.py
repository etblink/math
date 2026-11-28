"""Independent rational Gaussian moments via det(I-T)^(-9/2), not Stein.
Reassemble from frozen homogeneous coefficients. Uniform sphere pair integral
by substitution t/sqrt(Delta); common pi^(27/2) normalization omitted.
"""
import json, math, hashlib, itertools
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
D=Path(__file__).resolve().parent

def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def load(name,pin):
 b=(D/name).read_bytes();assert blob(b)==pin,(name,blob(b));return json.loads(b)
def add(*pairs):
 d=defaultdict(F)
 for a,p in pairs:
  for k,v in p.items():d[k]+=a*v
 return {k:v for k,v in d.items() if v}
def mul(p,q,limit=100):
 d=defaultdict(F)
 for a,u in p.items():
  for b,v in q.items():
   k=tuple(x+y for x,y in zip(a,b))
   if sum(k)<=limit:d[k]+=u*v
 return {k:v for k,v in d.items() if v}
def mono(n,i=None):return {tuple(int(k==i) for k in range(n)):F(1)}
def power(p,n,dim):
 out=mono(dim)
 for _ in range(n):out=mul(out,p)
 return out
# Six formal entries, diagonal and off-diagonal; determinant from permutations.
X=[mono(6,i) for i in range(6)];one=mono(6)
T=[[X[0],X[3],X[4]],[X[3],X[1],X[5]],[X[4],X[5],X[2]]]
Iminus=[[add((int(i==j),one),(-1,T[i][j])) for j in range(3)] for i in range(3)]
def det(A,dim):
 return add(*[((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)),mul(mul(A[0][p[0]],A[1][p[1]]),A[2][p[2]])) for p in itertools.permutations(range(3))])
Z=add((1,det(Iminus,6)),(-1,one));cap=11
mgf=one;term=one;c=F(1)
for k in range(1,cap+1):
 term=mul(term,Z,cap);c*=F(-9,2)-(k-1);c/=k;mgf=add((1,mgf),(c,term))
print('MGF coefficients',len(mgf),flush=True)
@cache
def gram_moment(p):
 # Off-diagonal variables occur twice in tr(TG). Each row of X scales by sqrt(lambda_i).
 n0,n1,n2,a,b,c=p
 ex=(2*n0+a+b,2*n1+a+c,2*n2+b+c)
 v=mgf.get(p,F(0))*math.prod(math.factorial(j) for j in p)/2**(a+b+c)
 if any(j%2 for j in ex):assert not v;return None,F(0)
 return tuple(j//2 for j in ex),v
G=T
s=add(*[(1,G[i][i]) for i in range(3)])
u=add(*[(1,mul(G[i][i],G[j][j])) for i,j in itertools.combinations(range(3),2)],*[(-1,mul(G[i][j],G[i][j])) for i,j in itertools.combinations(range(3),2)])
v=det(G,6)
G00=G[0][0];G200=add(*[(1,mul(G[0][i],G[i][0])) for i in range(3)])
assert gram_moment((1,0,0,0,0,0))[1]==F(9,2)
assert gram_moment((0,0,0,2,0,0))[1]==F(9,4)
@cache
def poly_expect(e,p):
 P=mul(mul(power(s,e[0],6),power(u,e[1],6)),power(v,e[2],6));P=mul(P,[one,G00,G200][p]);assert max(map(sum,P),default=0)<=cap
 out=defaultdict(F)
 for k,c in P.items():
  ex,m=gram_moment(k)
  if m:out[ex]+=c*m
 return {k:c for k,c in out.items() if c}
# Reduce a covariant diagonal component into e1,e2,e3,lambda0 using
# lambda1+lambda2=e1-lambda0, lambda1*lambda2=e2-e1*lambda0+lambda0^2.
S,U,V,L=[mono(4,i) for i in range(4)];I=mono(4)
q=add((1,S),(-1,L));r=add((1,U),(-1,mul(S,L)),(1,mul(L,L)))
@cache
def psum(n):
 if n==0:return add((2,I))
 if n==1:return q
 return add((1,mul(q,psum(n-1))),(-1,mul(r,psum(n-2))))
def reduce_CH(P):
 out=defaultdict(F)
 def inc(a,b,c,j,k):
  if not k:return
  if j<3:out[a,b,c,j]+=k
  else:
   inc(a+1,b,c,j-1,k);inc(a,b+1,c,j-2,-k);inc(a,b,c+1,j-3,k)
 for x,k in P.items():inc(*x,k)
 return {x:k for x,k in out.items() if k}
@cache
def covmoment(e,p):
 P=poly_expect(e,p);out={}
 for (a,b,c),k in P.items():
  assert P.get((a,c,b))==k
  if b<c:continue
  z=mul(mul(power(L,a,4),power(r,c,4)),psum(b-c) if b>c else I)
  out=add((1,out),(k,z))
 out=reduce_CH(out)
 if p==0:assert all(j==0 for a,b,c,j in out)
 return out
# Direct rational integration of polynomials in z=(n dot m)^2, Delta=D0-hk*z.
@cache
def orientation(w1,w2,e,kind,j):
 a,b=widths[w1];c,d=widths[w2];assert b==d
 g=(a+c)/2;h=(a-b)/2;k=(c-d)/2;hk=h*k;D0=(g-h)*(g-k);D1=D0-hk;assert D1==g*b and D1>0
 z=mono(1,0);o=mono(1);delta=add((D0,o),(-hk,z));k1=3*g-h-k;k2=2*g-h-k
 i,l,n=e;P=power(add((1,delta),(g*k2,o)),i,1);P=add((k1**l,P));L0=i+l+n
 # numerator for tr(K^-j), n^T K^-j n, m^T K^-j m, (n dot m)n^T K^-j m
 if kind=='scalar':assert j==0;num=o;dp=0
 elif kind=='I':
  if j==0:num=add((3,o));dp=0
  elif j==1:num=add((F(1,g),delta),(k2,o));dp=1
  else:
   # tr inv^2=(tr inv)^2-2 e2(inv)
   num=add((1,power(add((F(1,g),delta),(k2,o)),2,1)),(-2*k1/g,delta));dp=2
 elif kind in ('n','m'):
  h0=k if kind=='n' else h
  if j==0:num=o;dp=0
  elif j==1:num=add((g-h0,o),(h0,z));dp=1
  else:num=add(((g-h0)**2,o),(h0*(2*g-h0),z));dp=2
 elif kind=='cross':
  dp=j
  if j==0:num=z
  elif j==1:num=add((g,z))
  else:num=add((g*g-hk,z),(hk,power(z,2,1)))
 else:raise ValueError(kind)
 P=mul(P,num);L0+=dp
 # Under y=t/sqrt(Delta), the factor (1+hk*y^2) has integer exponent 3+L0-r.
 result=F(0)
 for (r0,),coef in P.items():
  n0=3+L0-r0;assert n0>=0
  for t in range(n0+1):result+=coef*D0**(r0-4-L0)*math.comb(n0,t)*hk**t/(D1**(r0+t)*(2*r0+2*t+1))
 return result/g**(5+i+l+n)
@cache
def moment(w1,w2,e,p,kind):
 a,b=widths[w1];c,d=widths[w2];h=(a-b)/2;k=(c-d)/2
 P=covmoment(e,p)
 def J(k):return sum(coef*orientation(w1,w2,(i,l,n),k,j) for (i,l,n,j),coef in P.items())
 if kind=='scalar':assert p==0;return J('scalar')
 if kind=='I':return J('I')
 if kind=='A':return a*J('I')-2*h*J('n')
 if kind=='B':return c*J('I')-2*k*J('m')
 if kind=='BA':return a*c*J('I')-2*h*c*J('n')-2*k*a*J('m')+4*h*k*J('cross')
 raise ValueError(kind)
manifest=load('../LITERAL_FIXED52_TRIAL_001.json','1737fd8df46d561530ccc7b8cd3d7f3bc223148d');widths=[list(map(F,w)) for w in manifest['widths']]
x=load('reconstruction_13fit_2hold.json','aef623abeed41d60c3c5ce1462c26a4582364964');assert x['complete']
ref=load('reconstructed_grouped_integral.json','9c2fb0559bd8d38b1165adfad469c8791aa43a34')['result']
# Independent assembly: each section pair is integrated separately, with
# W=s added only to the common H integrand. No archived kernel coefficients.
records={f:{tuple(r['pair']):r.get('coefficients',[]) for r in rs} for f,rs in x['records'].items()}
keys=sorted({f"{r['width']},{r['degree']}" for r in manifest['rows']})
blocks=defaultdict(lambda:defaultdict(F));count=0
for left,right in itertools.product(keys,repeat=2):
 w1,w2=int(left[0]),int(right[0]);B=blocks[w1,w2]
 def rows(f,a=left,b=right):
  return records[f][tuple(sorted((a,b))) if f in ('mass','y','v','tau') else (a,b)]
 def calc(f,fac=1,tag='scalar',a=left,b=right,shift=(0,0,0),padd=0,which='common'):
  for r in rows(f,a,b):
   e=tuple(i+j for i,j in zip(r['exponents'],shift));p=r['G_power']+padd;co=F(r['coefficient'])*fac
   if which=='mass':B['mass']+=co*moment(w1,w2,e,p,tag)
   elif which=='aux':B['aux']+=co*moment(w1,w2,e,p,tag)
   else:
    B['H']+=co*moment(w1,w2,e,p,tag);B['aux']+=co*moment(w1,w2,(e[0]+1,e[1],e[2]),p,tag)
 calc('mass',which='mass');calc('mass',F(1,2),'BA',padd=1);calc('mass',shift=(0,1,0));calc('y');calc('tau',F(1,2));calc('nu',F(-1,2),'A');calc('nu',F(-1,2),'B',a=right,b=left);calc('t',F(1,8),'B',which='aux');calc('beta',F(-1,8),which='aux');calc('v',F(-1,8),which='aux');count+=1
 if count%64==0:print('section pairs',count,flush=True)
report={'scope':'Independent determinant-MGF Gaussian moments and direct section-by-section rational orientation integration; frozen occupation coefficients; no new Lean qualification','input_pins':{'reconstruction':'aef623abeed41d60c3c5ce1462c26a4582364964','manifest':'1737fd8df46d561530ccc7b8cd3d7f3bc223148d','comparison_only':'9c2fb0559bd8d38b1165adfad469c8791aa43a34'},'mgf_degree':cap,'mgf_terms':len(mgf),'section_pairs':count,'moment_cache':moment.cache_info().currsize,'covmoment_cache':covmoment.cache_info().currsize,'blocks':{},'totals':{},'checks':{}}
fmt=lambda x:f'{x.numerator}/{x.denominator}'
for (i,j),b in blocks.items():
 k=f'{i},{j}';report['blocks'][k]={n:fmt(b[n]) for n in ('mass','H','aux')};assert all(b[n]==F(ref['blocks'][k][n]['exact']) for n in ('mass','H','aux'))
totals={n:sum(b[n] for b in blocks.values()) for n in ('mass','H','aux')};report['totals']={n:fmt(v) for n,v in totals.items()};assert all(v==F(ref['totals'][n]['exact']) for n,v in totals.items());M,H,A=[totals[n] for n in ('mass','H','aux')];margin=25*M-66*(A+H/16);assert margin>0;report['checks']={'width_blocks_exact':12,'totals_exact':3,'strict_margin':True};report['q_delta']=fmt((A+H/16)/M);report['fidelity_bound']=fmt(margin/(25*M));(D/'audit_mgf_integral.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2),flush=True)
