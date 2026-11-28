"""Mass-only exact diagnostic from the ten static occupation fixtures.
No historical kernel coefficients or weighted-energy inputs. Donor recurrence:
bfss-yukawa-moments/integrate_mass.py, blob 6ffe47c4edf5d289ffaf6c2b17ab91d1998ef1df.
The mass-only design is not the full weighted fit and has no excluded holdouts yet.
"""
import json, math
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from reconstruct_full_sections import D,FIT,plan,matmul,blob,canon,fmt
O=(0,0,0);S=(1,0,0);U=(0,1,0)
def addex(a,b):return tuple(x+y for x,y in zip(a,b))
def plus(*terms):
 z=defaultdict(F)
 for c,p in terms:
  if c:
   for e,v in p.items():z[e]+=c*v
 return {e:v for e,v in z.items() if v}
def times(p,q):
 z=defaultdict(F)
 for e,a in p.items():
  for f,b in q.items():z[addex(e,f)]+=a*b
 return {e:v for e,v in z.items() if v}
def shift(p,e):return {addex(k,e):v for k,v in p.items()}
def mono(e):return {e:F(1)}
@cache
def E0(k,l,m):
 if (k,l,m)==O:return mono(O)
 if k:return plus(*[(1,p) for p in E1(k-1,l,m)])
 if l:return plus((F(1,2),E0(2,l-1,m)),*[(F(-1,2),p) for p in E2(0,l-1,m)])
 a,b,c=E2(0,0,m-1),E1(1,0,m-1),E0(0,1,m-1)
 return plus(*[(F(2*m+5,6),shift(plus((1,a[i]),(-1,b[i]),(1,c)),tuple(int(j==i) for j in range(3)))) for i in range(3)])
@cache
def E1(k,l,m):
 out=[]
 for i in range(3):
  p=plus((9+2*m,E0(k,l,m)),*(([(2*k,E1(k-1,l,m)[i])] if k else [])+([(2*l,E1(k+1,l-1,m)[i]),(-2*l,E2(k,l-1,m)[i])] if l else [])))
  out.append(shift(plus((F(1,2),p)),tuple(int(j==i) for j in range(3))))
 return tuple(out)
@cache
def E2(k,l,m):
 out=[]
 for i in range(3):
  p=plus((1,E0(k+1,l,m)),(10+2*l+2*m,E1(k,l,m)[i]),*(([(2*k,E2(k-1,l,m)[i])] if k else [])+([(-2*l,E0(k,l-1,m+1))] if l else [])))
  out.append(shift(plus((F(1,2),p)),tuple(int(j==i) for j in range(3))))
 return tuple(out)
e1={tuple(int(i==j) for i in range(3)):F(1) for j in range(3)};e2={tuple(int(i!=j) for i in range(3)):F(1) for j in range(3)};e3={(1,1,1):F(1)}
@cache
def elementary_power(e):
 p=mono(O)
 for x,n in zip([e1,e2,e3],e):
  for _ in range(n):p=times(p,x)
 return p
@cache
def symmetric(e):
 p=E0(*e).copy();out={}
 while p:
  a,b,c=max(p);assert a>=b>=c,(e,a,b,c);k=(a-b,b-c,c);v=p[a,b,c];out[k]=v;p=plus((1,p),(-v,elementary_power(k)))
 return out
widths=[(F(29,10),F(29,20)),(F(87,20),F(29,20))]
@cache
def exact(e,iw,jw):
 a,b=widths[iw];c,d=widths[jw];assert b==d
 gamma=(a+c)/2;eta=(a-b)/2;xi=(c-d)/2;D0=(gamma-eta)*(gamma-xi);D1=D0-eta*xi;k1=3*gamma-eta-xi;k2=2*gamma-eta-xi
 @cache
 def R(L):
  n=3+L;return D0**(-4-L)*sum(F(math.comb(n,t),2*t+1)*(eta*xi)**t/D1**t for t in range(n+1))
 return sum(v*sum(math.comb(i,t)*(gamma*k2)**(i-t)*k1**j*R(i+j+k-t) for t in range(i+1))/gamma**(5+i+j+k) for (i,j,k),v in symmetric(e).items())
def main():
 tags=FIT[:10];vals={};pins={};rawpins={};sym=None
 # 122 may have only a static receipt until its full fixture completes.
 for tag in tags:
  raw=(D/f'full_{tag}_static.json').read_bytes();r=json.loads(raw);assert r['diag']==list(map(int,tag));assert r['limb_self_checks']==16
  c=canon({k:r[k] for k in ('diag','sym','mass','y','v')});h=blob(c)
  if tag=='122':assert h=='6680c8aba54d9269538946aa7d370d65982da45f'
  else:
   a=json.loads((D/f'full_audit_{tag}.json').read_bytes());assert not a['errors'] and a['static_sha']==h and a['raw_static_sha']==blob(raw)
  if sym is None:sym=r['sym']
  assert r['sym']==sym and len(r['mass'])==136
  vals[tag]=list(map(F,r['mass']));pins[tag]=h;rawpins[tag]=blob(raw)
 blocks=defaultdict(lambda:defaultdict(F));records=[];checks=0;zeros=0
 for i,(l,r) in enumerate(sym):
  w,d=map(int,l.split(','));v,e=map(int,r.split(','));deg=d+e;y=[vals[t][i] for t in tags]
  if deg%2:assert not any(y);zeros+=len(y);records.append(dict(pair=[l,r],degree=deg,parity_zero=True));continue
  terms,idx,A,rank,left=plan(tuple(tags),deg,False);assert rank==len(terms) and left is not None
  coeff=matmul(left,y);assert matmul(A,coeff)==y;checks+=len(y)
  records.append(dict(pair=[l,r],degree=deg,coefficients=[dict(exponents=[a,b,c],G_power=j,coefficient=fmt(x)) for (a,b,c,j),x in zip(terms,coeff) if x]))
  for (a,b,c,j),x in zip(terms,coeff):
   assert j==0
   blocks[w,v][a,b,c]+=x
   if l!=r:blocks[v,w][a,b,c]+=x
 assert len(blocks)==4 and len(records)==136 and checks==720 and zeros==640
 B={','.join(map(str,w)):{'monomials':sum(bool(c) for c in p.values()),'exact':fmt(sum(c*exact(e,*w) for e,c in p.items() if c))} for w,p in blocks.items()}
 total=sum(F(r['exact']) for r in B.values());assert total>0 and B['0,1']==B['1,0'];assert all(r['monomials']==40 for r in B.values())
 ref=F('353361761469770952048034955101861314317019894832640890777443109532699057703298080440320000/62444510348188809411668892530031145348540041')
 # This archived value is a comparison only, never a fit or integration input.
 result=dict(scope='Independent occupation-derived mass interpolation and exact donor-moment integration; analytical source premises and excluded holdouts still required; no energy claim',fit=tags,holdouts=[],static_pins=pins,raw_static_pins=rawpins,checks=dict(fit=checks,parity=zeros),records=records,blocks=B,mass=fmt(total),mass_decimal=float(total),archive_mass_equal=total==ref)
 (D/'reconstructed_mass_10fit.json').write_bytes(canon(result));print(json.dumps({k:v for k,v in result.items() if k!='records'},indent=2));assert total==ref
if __name__=='__main__':main()
