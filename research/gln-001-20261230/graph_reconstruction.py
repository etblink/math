"""Exact Galerkin graph/mass projection test. Uses archived section forms only."""
import json,hashlib,sys
from pathlib import Path
from fractions import Fraction as F
p=Path('research/zero-modes-20261223/fixed52-profile-search-20261229/gram.json')
raw=p.read_bytes();sha=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
assert sha=='f3202ac72dbe63f572de3d72865295983c7b98f8'
x=json.loads(raw);names=x['sections'];n=len(names);assert n==16
data={k:[[F(z) for z in row] for row in v] for k,v in x['matrices'].items()}
M=data['M'];A=[[data['K'][i][j]+data['L'][i][j]+data['B'][i][j] for j in range(n)] for i in range(n)]
B=[[M[i][j]+A[i][j] for j in range(n)] for i in range(n)]
def mv(G,v):return [sum(a*b for a,b in zip(r,v)) for r in G]
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def form(G,v):return dot(v,mv(G,v))
def solve(G,b):
    G=[r[:]+[v] for r,v in zip(G,b)];n=len(b);piv=[]
    for k in range(n):
        t=G[k][k];assert t>0;piv.append(t)
        for i in range(k+1,n):
            c=G[i][k]/t
            for j in range(k,n+1):G[i][j]-=c*G[k][j]
    v=[F(0)]*n
    for k in range(n-1,-1,-1):v[k]=(G[k][-1]-sum(G[k][j]*v[j] for j in range(k+1,n)))/G[k][k]
    return v,piv
one=[F(1)]*n;mass=form(M,one);energy=form(A,one);rho=energy/mass
assert F(3744878271,10**10)<rho<F(37448782712,10**11)
for G in [M,A,B]:
    assert G==[list(v) for v in zip(*G)]
    solve(G,[F(0)]*n)
k=F(23,10)
# Radius squared is (1-sqrt(k*rho))^2/(1+k).
# Exact rational bracketing of the square root, no float premise.
assert F(928,1000)**2<k*rho<F(929,1000)**2
rad_lo=(1-F(929,1000))**2/(1+k);rad_hi=(1-F(928,1000))**2/(1+k)
cases={
 'pure_S': [i for i,l in enumerate(names) if int(l.split(',')[1]) in [1,2,3,4,6]],
 'drop_both_degree_2': [i for i,l in enumerate(names) if int(l.split(',')[1])!=2],
 'drop_0_2': [i for i,l in enumerate(names) if l!='0,2'],
 'drop_1_2': [i for i,l in enumerate(names) if l!='1,2'],
 'all':list(range(n))}
out={}
for case,I in cases.items():
    out[case]={}
    for label,G in [('mass',M),('graph',B)]:
        b=mv(G,one);g=[[G[i][j] for j in I] for i in I];r=[b[i] for i in I]
        sol,piv=solve(g,r)
        z=[F(0)]*n
        for i,v in zip(I,sol):z[i]=v
        err=[a-b for a,b in zip(one,z)]
        assert all(mv(G,err)[i]==0 for i in I)
        d=form(G,err)/mass;dB=form(B,err)/mass;dM=form(M,err)/mass
        assert d>=0 and dB>=dM>=0 and form(G,one)==form(G,z)+form(G,err)
        rnew=form(A,z)/form(M,z)
        out[case][label]={'support':[names[i] for i in I],'distance_sq_over_original_mass':str(d),'graph_distance_sq_over_original_mass':str(dB),'mass_distance_sq_over_original_mass':str(dM),'projected_ratio':str(rnew),'projected_margin_passes':k*rnew<1,'inside_sufficient_radius':dB<rad_lo,'outside_sufficient_radius':dB>rad_hi,'coefficients':[str(a) for a in z]}
# Schur complement of graph probes. It proves exactly how many independent
# directions remain unseen on the 16-dimensional source span.
I=cases['pure_S'];J=[i for i in range(n) if i not in I]
W=[[B[i][j] for j in I] for i in I]
cols=[solve(W,[B[i][j] for i in I])[0] for j in J]
S=[[B[j][l]-sum(B[j][i]*c for i,c in zip(I,col)) for l,col in zip(J,cols)] for j in J]
assert S==[list(r) for r in zip(*S)] and len(solve(S,[F(0)]*len(J))[1])==6
assert sum(sum(r) for r in S)/mass==F(out['pure_S']['graph']['graph_distance_sq_over_original_mass'])
# Greedy graph recovery, each candidate evaluated by exact arithmetic.
def bestproj(I):
    b=mv(B,one);sol,_=solve([[B[i][j] for j in I] for i in I],[b[i] for i in I])
    z=[F(0)]*n
    for i,v in zip(I,sol):z[i]=v
    err=[a-b for a,b in zip(one,z)]
    d=form(B,err)/mass;ratio=form(A,z)/form(M,z)
    return d,ratio
greedy=[];I=I[:]
for _ in range(len(J)):
    d,j,r=min((d,j,r) for j in J if j not in I for d,r in [bestproj(I+[j])])
    I.append(j);greedy.append(dict(added=names[j],distance_sq_over_mass=str(d),ratio=str(r),passes=k*r<1))
full=dict(input_git_blob=sha,original_ratio=str(rho),K=str(k),overlap_floor=str(1-k*rho),radius_sq_bounds=[str(rad_lo),str(rad_hi)],projections=out,unseen_sections=[names[j] for j in J],schur_complement=[[str(v) for v in r] for r in S],schur_rank=len(J),greedy=greedy)
encoded=json.dumps(full,indent=2)+"\n"
if "--full" in sys.argv:
    sys.stdout.write(encoded)
else:
    # Compact receipt has outward rational enclosures and a hash binding the
    # exact full projection coefficients, Schur complement and ratios.
    scale=10**12
    def enclose(x):
        q=F(x)*scale;l=q.numerator//q.denominator;h=-(-q.numerator//q.denominator)
        return [l,h]
    compact={k:v for k,v in full.items() if k not in ('projections','schur_complement','greedy')}
    compact['full_output_sha256']=hashlib.sha256(encoded.encode()).hexdigest()
    compact['enclosure_denominator']=scale
    compact['projections']={}
    for case,z in out.items():
        compact['projections'][case]={}
        for mode,r in z.items():
            compact['projections'][case][mode]={a:enclose(b) if a.endswith('_over_original_mass') or a=='projected_ratio' else b for a,b in r.items() if a!='coefficients'}
    compact['greedy']=[dict(added=r['added'],distance_sq_over_mass=enclose(r['distance_sq_over_mass']),ratio=enclose(r['ratio']),passes=r['passes']) for r in greedy]
    print(json.dumps(compact,indent=2))
