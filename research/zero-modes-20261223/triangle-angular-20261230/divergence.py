"""Independent coefficient checks of the divergence identities for FIXED52.
Run from a pinned checkout with Python 3.10+ and assertions enabled.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib, json

DIR=Path(__file__).resolve().parents[1]/'triangle-derivatives-20261230'
def read(name,sha):
    x=(DIR/name).read_bytes()
    assert hashlib.sha256(x).hexdigest()==sha
    return {(r['family'],*r['pair']):{tuple(map(int,t.split(','))):Fraction(c)
            for t,c in r['coefficients'].items()} for r in json.loads(x)['records']}

records=read('directional.json','f453fa9e5f9b55dd90ae8c1003f5bf1f0a5c94ed9c9bd82c7ca126d8a34cc437')
def angular():return read('angular_full.json','509ed28b0660f3ecaed57699af820e5947f8bd3455721dd8b493f95dae4bd6ff')
labels=sorted({l for f,l,r in records})
assert len(labels)==16
def clean(z):return {k:v for k,v in z.items() if v}
def minus(x,y):
    z=Counter(x)
    z.subtract(y)
    return clean(z)

def divergence(mat):
    # T=aI+bG+cG^2, b_field = X[(a/v)adj G + bI + cG].
    out=Counter()
    for (i,j,k,p),f in mat.items():
        if p==0:
            assert k>=1
            out[i,j+1,k-1]+=(7+2*(k-1))*f
            if i:out[i-1,j,k]+=6*i*f
            if j:out[i+1,j-1,k]+=4*j*f
        elif p==1:
            out[i,j,k]+=(27+2*i+4*j+6*k)*f
        else:
            assert p==2
            out[i+1,j,k]+=(13+2*i+2*j+2*k)*f
            if i:out[i-1,j+1,k]-=4*i*f
            if j:out[i,j-1,k+1]-=6*j*f
    return clean(out)

if __name__=="__main__":
    records.update(angular())
    n=Counter()
    for l,r in product(labels,repeat=2):
        t=records['t',l,r]
        beta=records['beta',l,r]
        rev=records['beta',r,l]
        div=divergence(t)
        assert minus(beta,rev)==div,(l,r)
        n['beta_reverse_checked']+=1
        n['beta_asymmetric_ordered']+=bool(div)
        n['wrong_sign_detected']+=minus(rev,beta)!=div
        nu=records['nu',l,r]
        delta=minus(divergence(nu),records['tau',*sorted((l,r))])
        n['nu_divisible_constant_checked']+=1
        if int(r[-1])==1:
            assert not delta,(l,r)
            n['tau_degree_one_right_checked']+=1
        if int(l[-1])%2==int(r[-1])%2 and int(r[-1])==1:
            n['degree_one_right_same_parity']+=1
        if int(l[-1])%2==int(r[-1])%2 and not delta:
            n['zero_laplacian_pairing_same_parity']+=1
    print(json.dumps(n,indent=2))
