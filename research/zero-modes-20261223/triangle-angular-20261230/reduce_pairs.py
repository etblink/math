"""Reconstruct tau and beta from 50 selected unordered entries plus upstream data.
Python 3.10+, run with assertions enabled. All polynomial arithmetic is rational.
"""
from collections import Counter,defaultdict
from itertools import product
from fractions import Fraction as F
import hashlib,json
from pathlib import Path
from divergence import records,labels,minus,clean,divergence,read,angular

root=Path(__file__).resolve().parents[2]
def load(p,h):
    raw=(root/p).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==h
    return json.loads(raw)

manifest=load('computational/python-first-20261124/bfss-physical-implication/LITERAL_FIXED52_TRIAL_001.json',
              '7337b0741189446b095351e8eaff50d70a9e0577c750e111c3e15b1c7e9ebd03')
moments=load('zero-modes-20261223/triangle-moments-20261230/moments.json',
             '9ce07f915cc5b9b897b31e8995b0814095f4ee30eebaa2cb14d83c84424587f8')['moments']
mixed=load('zero-modes-claude-mixed-20261230/checks/mixed_polynomials.json',
           '31a400c59ec03e7c081647398bfff46781a7fb17b046d9062db6579f4003b77e')
M=read('../triangle-mixed-20261230/mixed_moments.json','f69333c88da48809b2b36d86f75ae20ec4c2beb625cd9cc75893178a0beeb6a1')

def mono(i=0,j=0,k=0,v=1):
    return {(i,j,k):F(v)} if v else {}
def plus(*args):
    out=Counter()
    for p in args:out.update(p)
    return clean(out)
def scale(a,p):return clean({e:a*c for e,c in p.items()})
def mul(p,q):
    out=Counter()
    for x,a in p.items():
        for y,b in q.items():out[tuple(i+j for i,j in zip(x,y))]+=a*b
    return clean(out)
def deriv(p,j):
    return {tuple(t-(a==j) for a,t in enumerate(e)):v*e[j] for e,v in p.items() if e[j]}
s,u,v=mono(1),mono(0,1),mono(0,0,1)
tr=[mono(v=3),s,minus(mul(s,s),scale(2,u))]
for i in (3,4):
    tr.append(plus(mul(s,tr[i-1]),scale(-1,mul(u,tr[i-2])),mul(v,tr[i-3])))
def grad_pair(p,T):
    # d p paired with a vector field whose symmetric X^T contraction is T.
    q=[{}, {}, {}]
    for (i,j,k,h),val in T.items():
        for n in range(3):q[n]=plus(q[n],mul(mono(i,j,k,val),tr[h+n]))
    return scale(2,plus(mul(deriv(p,0),q[0]),mul(deriv(p,1),minus(mul(s,q[0]),q[1])),
                        mul(deriv(p,2),plus(q[2],scale(-1,mul(s,q[1])),mul(u,q[0])))))

def deg(l):return int(l[-1])
rows=defaultdict(dict)
for r in manifest['rows']:
    l=f"{r['width']},{r['degree']}"
    key=r['seed'],r['power']
    rows[l][key]=plus(rows[l].get(key,{}),mono(*r['exponents'],int(r['coefficient'])))
def coeff(l):
    p=rows[l]['S',deg(l)]
    assert len(p)==1 and (0,0,0) in p
    return p[0,0,0]
# Exact triangular elimination of pure S powers for the second width.
relations={}
for d in (1,2,3,4,6):
    l=f'1,{d}'
    remain=dict(rows[l])
    sub={}
    for j in range(d,0,-2):
        r=f'0,{j}'
        mult=scale(1/coeff(r),remain.get(('S',j),{}))
        if not mult:continue
        sub[r]=mult
        for key,p in rows[r].items():
            remain[key]=minus(remain.get(key,{}),mul(mult,p))
    assert not any(remain.values())
    relations[l]=sub
basis=[l for l in labels if l not in relations]
assert len(basis)==11
def seed_pair(l):
    out={}
    for (family,j),p in rows[l].items():
        if family=='S':
            q={tuple(map(int,e.split(','))):F(c) for e,c in moments[str(j)].items()}
        else:
            key=('SP_' if family=='Phi' else 'SH_')+str(j)
            q={tuple(e):F(c) for e,c in mixed[key]}
        out=plus(out,mul(p,q))
    return out
def mass(l,r):return M['mass',*sorted((l,r))]
def low_delta(l,r):
    if deg(r)==1:return {}
    if deg(r)==2:return scale(1440*coeff(r),seed_pair(l))
    assert deg(r)==3
    a=3992*coeff(r)+58*rows[r]['S',1][1,0,0]
    return scale(a/coeff('0,1'),mass(l,'0,1'))
def order(l):return deg(l),l
# Keep lower degree on the right for the Ward or Laplacian reduction.
slots={f:[] for f in ('tau','beta')}
for f,low in [('tau',3),('beta',1)]:
    for l,r in product(basis,repeat=2):
        if (deg(l)+deg(r))%2 or order(l)<order(r) or deg(r)<=low:continue
        slots[f].append((l,r))
chosen={f:{} for f in slots}
def calculate(f,l,r):
    if (deg(l)+deg(r))%2:return {}
    if l in relations:
        return plus(*(plus(mul(p,calculate(f,q,r)),grad_pair(p,records['nu',q,r]) if f=='tau' else {})
                      for q,p in relations[l].items()))
    if r in relations or order(l)<order(r):
        return plus(calculate(f,r,l),divergence(records['t',l,r]) if f=='beta' else {})
    if f=='beta' and deg(r)==1:return scale(-8,mass(l,r))
    if f=='tau' and deg(r)<=3:return minus(divergence(records['nu',l,r]),low_delta(l,r))
    return chosen[f][l,r]

def check():
    raw=json.loads(Path(__file__).with_name('selected.json').read_bytes())['records']
    assert len(raw)==50
    for r in raw:
        chosen[r['family']][tuple(r['pair'])]={tuple(map(int,e.split(','))):F(c) for e,c in r['coefficients'].items()}
    assert all(set(chosen[f])==set(slots[f]) for f in slots)
    generated={(f,l,r):calculate(f,l,r) for f in slots for l,r in product(labels,repeat=2)}
    target_table=angular()
    count=Counter()
    for f in ('tau','beta'):
        for l,r in product(labels,repeat=2):
            target=target_table[f,*sorted((l,r))] if f=='tau' else target_table[f,l,r]
            assert generated[f,l,r]==target,(f,l,r)
            count[f]+=1
    assert [len(chosen[f]) for f in ('tau','beta')]==[20,30]
    print(json.dumps({'basis':basis,'selected':{f:list(p) for f,p in chosen.items()},
          'number_selected':{f:len(p) for f,p in chosen.items()},
          'ordered_reconstructed':count},indent=2))
if __name__=='__main__':check()
