"""Exact finite coefficient and scalar tests for the projected Hardy estimate.
Usage: python projected_hardy.py GAMMA_SOURCE GRAM_JSON TRIAL_MANIFEST
Run in repository layout; uses the existing pinned gamma reader. No Fock matrices,
Lean replay or native O5 evaluation. Integer matrices are 16 by 16; entry magnitudes
are bounded below 2^31 in products and traces (all arithmetic here fits int64).
"""
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np

# Reuse the actual source reader rather than copying the gamma tables.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "multiplets-20261227" / "checks"))
from anchor_chiral_basis import matrices, require

def pin(path, expected):
    raw = Path(path).read_bytes()
    require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == expected, "blob pin " + str(path))
    return raw

g = matrices(Path(sys.argv[1]).read_bytes())
gram = json.loads(pin(sys.argv[2], "f3202ac72dbe63f572de3d72865295983c7b98f8"))
manifest = json.loads(pin(sys.argv[3], "1737fd8df46d561530ccc7b8cd3d7f3bc223148d"))
I = np.eye(16, dtype=np.int64)
for i in range(9):
    require(np.array_equal(g[i], g[i].T), "symmetric gamma")
    for j in range(9):
        require(np.array_equal(g[i]@g[j]+g[j]@g[i],2*int(i==j)*I), "Clifford")

planes = [(0, 1), (2, 3), (4, 5), (6, 7)]
A = sum(g[i]@g[j] for i,j in planes)
B = -A@A
D = 192  # positive common denominator
P = [3*(B-4*I)@(B-16*I), 4*B@(16*I-B), B@(B-4*I)]
ranks = [6,8,2]
require(np.array_equal(sum(P), D*I), "projector partition")
for p,d,e in zip(P,ranks,(0,4,16)):
    require(np.array_equal(p,p.T) and np.array_equal(p@p,D*p), "orthogonal projector")
    require(np.trace(p)==D*d and np.array_equal(B@p,e*p), "rank/eigenvalue")
for i,p in enumerate(P):
    for j,q in enumerate(P):
        if i!=j: require(not (p@q).any(), "orthogonal ranges")

# 112 times the literal sum of originalHardyY coefficients in G2.
# Independently compare the direct plane sum and the shorter Clifford formula.
def coeffs(vector_factor=7,triple_factor=2):
    out=[]
    for k in range(9):
        y=np.zeros((16,16),dtype=np.int64)
        for i,j in planes:
            if k==i: y+=vector_factor*g[j]
            elif k==j: y-=vector_factor*g[i]
            else: y+=triple_factor*(g[k]@g[i]@g[j])
        out.append(y)
    return out
Y=coeffs()
for k,y in enumerate(Y):
    rotate=(g[k+1] if k%2==0 else -g[k-1]) if k<8 else np.zeros_like(I)
    require(np.array_equal(y,2*g[k]@A+5*rotate),"literal/short coefficient")

def trace_table(p,Y):
    return np.array([[np.trace(p@a@b.T) for b in Y] for a in Y],dtype=np.int64)
# The antisymmetric part of a coefficient table drops out of x_k x_l.
expected=[(486,0),(488,128),(2,128)]
qs=[]; table=[]
for p,d,(a,b) in zip(P,ranks,expected):
    T=trace_table(p,Y)
    target=D*np.diag([a]*8+[b])
    require(np.array_equal(T+T.T,2*target),"projected tau polynomial coefficients")
    # 1/2 from normalized Majoranas; average x8 mass = total/9.
    q=F(8*a+b,2*112**2*9)
    qs.append(q)
    table.append(dict(rank=d,transverse=a,axis8=b,moment=str(q),rank_times_moment=str(d*q)))
require(qs==[F(27,1568),F(1,56),F(1,1568)],"exact group norms")
require(sum(qs)==F(1,28),"recover previous total")
require([d*q for d,q in zip(ranks,qs)]==[F(81,784),F(1,7),F(1,784)],"grouped Cauchy factors")
# A direct rational upper bound on K=(2S/(2-sqrt(2)S))^2.
S0=F(7352,10000); R0=F(14143,10000)
require(S0>F(5,14) and (S0-F(5,14))**2>F(1,7),"S upper bound")
require(R0>0 and R0**2>2 and 2-R0*S0>0,"sqrt2 and denominator")
K0=F(47,20)
require((2*S0/(2-R0*S0))**2<K0,"rational Hardy upper bound")
# Exact lower bound for K proving its reciprocal is below 43/100.
Sl=F(735,1000); Rl=F(1414,1000)
require(Sl>F(5,14) and (Sl-F(5,14))**2<F(1,7),"S lower bound")
require(0<Rl and Rl**2<2 and 2-Rl*Sl>0,"sqrt2 lower bound")
require((2*Sl/(2-Rl*Sl))**2>F(100,43),"threshold < 43/100")

# Control incorrect normalization and triple sign, and a false rank.
controls={}
for label,wrong in [('no triples',coeffs(triple_factor=0)),('wrong triple sign',coeffs(triple_factor=-2)),('wrong vector factor',coeffs(vector_factor=8))]:
    controls[label]=any(not np.array_equal((T:=trace_table(p,wrong))+T.T,2*D*np.diag([a]*8+[b])) for p,(a,b) in zip(P,expected))
controls['wrong rank']=int(np.trace(P[0]))!=D*8
require(all(controls.values()),"coefficient controls")

Q={k:[[F(v) for v in row] for row in x] for k,x in gram['matrices'].items()}
names=gram['sections']
require(names==[f'{w},{d}' for w in (0,1) for d in range(1,9)],"literal section order")
require(set(Q)=={'M','K','L','B'},"weighted gram keys")
def ratio(c):
    z={k:sum(c[i]*v*c[j] for i,row in enumerate(m) for j,v in enumerate(row)) for k,m in Q.items()}
    require(z['M']>0,"positive mass")
    return (z['K']+z['L']+z['B'])/z['M']
# Original widths, original radial scale, simply reweighted homogeneous sections.
candidates={
    'original':[F(1)]*16,
    '50_rows_den50':[F(n,50) for n in [50,0,46,42,46,45,46,45,49,0,43,30,44,42,45,44]],
    '50_rows_den200':[F(n,200) for n in [200,0,183,169,185,181,185,179,196,0,173,122,176,166,180,176]],
}
results={}
for label,c in candidates.items():
    q=ratio(c)
    require(F(25,66)<q<F(20,47) if label!='original' else 0<q<F(25,66),"witness margin")
    support=[name for name,v in zip(names,c) if v]
    rows=[r for r in manifest['rows'] if f'{r["width"]},{r["degree"]}' in support]
    require(len(rows)==(52 if label=='original' else 50),"literal row count")
    if label!='original':
        require(sorted(r['label'] for r in manifest['rows'] if r not in rows)==[2,426],"literal row deletion")
    ctl={
        'relative parity sign':ratio([v*(-1 if int(n[-1])%2 else 1) for n,v in zip(names,c)])>F(20,47),
        'even only':ratio([v if int(n[-1])%2==0 else F(0) for n,v in zip(names,c)])>F(20,47),
        'odd only':ratio([v if int(n[-1])%2 else F(0) for n,v in zip(names,c)])>F(20,47),
    }
    require(all(ctl.values()),"witness controls")
    results[label]=dict(sections=len(support),rows=len(rows),coefficients=list(map(str,c)),weighted_ratio=str(q),weighted_ratio_float=float(q),overlap_lower_rational=str(1-K0*q),overlap_lower_float=float(1-K0*q),controls=ctl)
print(json.dumps(dict(gamma_blob='b9b8192055c70f0d001d7982669b9823c55562ed',group_table=table,coefficient_controls=controls,hardy_upper=str(K0),witnesses=results),indent=1))
