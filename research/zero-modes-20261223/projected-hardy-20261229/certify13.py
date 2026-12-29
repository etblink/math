"""13-section all-scale exclusion at the original widths.
Derived from fixed52-profile-search-20261229/certify.py (blob 1fab66c46551b504275882382890241eee62ec8d);
same rational tangent/rounding argument, new support size and threshold.
Usage: python certify13.py GRAM_JSON OUTPUT_JSON
"""
import hashlib, json, sys
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='f3202ac72dbe63f572de3d72865295983c7b98f8'
D=json.loads(raw); names=D['sections']; N=len(names); assert N==16
P={k:[[F(v) for v in row] for row in x] for k,x in D['matrices'].items()}
q=F(43,100)
# Exact positive diagonal congruence to near-unit mass diagonal.
sc=[]
for i in range(N):
 x=P['M'][i][i]; assert x>0
 e=(x.numerator.bit_length()-x.denominator.bit_length())//2
 sc.append(F(2)**(-e))
for k in P:
 P[k]=[[v*sc[i]*sc[j] for j,v in enumerate(row)] for i,row in enumerate(P[k])]
M,K,L,B=[P[k] for k in ('M','K','L','B')]
assert all(x[i][j]==x[j][i] for x in P.values() for i in range(N) for j in range(N))
# For each entry floor(2^80*x) is a lower scalar bound.
# Entrywise errors have magnitude <1 in integer units, hence spectral norm <= n.
# Subtract n I to obtain a Loewner lower bound, even for negative entries.
SCALE=1<<80
def lower(X,S):
 n=len(S); return [[(X[i][j]*SCALE).__floor__()-(n if i==j else 0) for j in S] for i in S]
def pos_int(X):
 X=[r[:] for r in X]; n=len(X); prev=1
 for k in range(n):
  piv=X[k][k]
  if piv<=0:return False
  for i in range(k+1,n):
   for j in range(i,n):
    z=X[i][j]*piv-X[i][k]*X[k][j]
    assert z%prev==0
    X[i][j]=X[j][i]=z//prev
  prev=piv
 return True
full=list(range(N)); subs=[list(s) for s in combinations(full,13)]
def pos(X,S):return pos_int(lower(X,S))
def Q(t):return [[K[i][j]+t*L[i][j]+t*t*B[i][j]-q*M[i][j] for j in full] for i in full]
def derivative(t):return [[L[i][j]+2*t*B[i][j] for j in full] for i in full]
def tangent(c,t):return [[K[i][j]+t*L[i][j]+(2*c*t-c*c)*B[i][j]-q*M[i][j] for j in full] for i in full]
assert pos(M,full) and pos(B,full) and pos(Q(F(0)),full)
assert not pos(Q(F(1)),full) # known negative direction
assert all(pos(Q(F(1)),s) for s in subs)
R=F(1)
while not (pos(Q(R),full) and pos(derivative(R),full)):R*=2;assert R<=65536
# Beyond R, Q(t)=Q(R)+(t-R)Q'(R)+(t-R)^2 B.
print('tail certified from',R,flush=True)
# For an interval [a,b], Q(t) >= affine tangent at c=(a+b)/2.
# Positivity at the endpoints proves positivity of the tangent for all t.
# Try full matrix first, then all maximal proper principal submatrices.
counts={'full_intervals':0,'proper_intervals':0,'bisects':0,'max_depth':0}
intervals=[]
def cover(a,b,dep=0):
 counts['max_depth']=max(dep,counts['max_depth'])
 c=(a+b)/2; A=tangent(c,a); Z=tangent(c,b)
 if pos(A,full) and pos(Z,full):
  counts['full_intervals']+=1;intervals.append([str(a),str(b),'full']);return
 if all(pos(A,s) and pos(Z,s) for s in subs):
  counts['proper_intervals']+=1;intervals.append([str(a),str(b),'proper']);return
 assert dep<30,(a,b)
 counts['bisects']+=1
 cover(a,c,dep+1);cover(c,b,dep+1)
cover(F(0),R)
print(counts,flush=True)
# Explicit exact comparison after numerical search, for full frozen coefficients
raw={k:[[F(v) for v in row] for row in x] for k,x in D['matrices'].items()}
vals={k:sum(map(sum,x)) for k,x in raw.items()}
t=-vals['L']/(2*vals['B'])
value=(vals['K']+t*vals['L']+t*t*vals['B'])/vals['M']
assert 0<value<q
out={'threshold':str(q),'maximal_subspaces':len(subs),'support_size':13,'tail':str(R),'counts':counts,'intervals':intervals,'frozen_scale_only':{'t':str(t),'t_float':float(t),'q':str(value),'q_float':float(value)},'all_coordinate_subspaces_of_dimension_at_most_13_excluded':True}
# Exact negative control: flip sign of one diagonal of synthetic 2x2 input.
assert pos_int([[3,1],[1,3]]) and not pos_int([[-3,1],[1,3]]) and not pos_int([[1,2],[2,1]])
json.dump(out,open(sys.argv[2],'w'),indent=1)
