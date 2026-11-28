"""Check global polynomial Ward identities on uniquely reconstructed section kernels.
No historical polynomial inputs; absent kernels remain absent.  All arithmetic Q.
"""
import json, sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from reconstruct_full_sections import D, blob, canon

def add(*terms):
    out=defaultdict(F)
    for c,p in terms:
        for k,v in p.items():out[k]+=c*v
    return {k:v for k,v in out.items() if v}

def shift(p,ex,j=0):
    return {tuple(x+y for x,y in zip(k,(*ex,j))):v for k,v in p.items()}

def deriv(p,i):
    return {tuple(x-(i==j) for j,x in enumerate(k)):v*k[i] for k,v in p.items() if k[i]}

S=(1,0,0);U=(0,1,0);V=(0,0,1);O=(0,0,0)
def tr(p):
    out=defaultdict(F)
    for (a,b,c,j),q in p.items():
        if j==0:out[a,b,c,0]+=3*q
        elif j==1:out[a+1,b,c,0]+=q
        elif j==2:
            out[a+2,b,c,0]+=q;out[a,b+1,c,0]-=2*q
        else:raise ValueError(j)
    return {k:v for k,v in out.items() if v}

def ward(m):
    # x_i d/dx_i m = 2g_i d/dg_i m; use the characteristic polynomial
    # g_i (u-sg_i+g_i^2)=v to remove the cubic power.
    ds,du,dv=(deriv(m,i) for i in range(3))
    return add((2,shift(ds,O,1)),(2,shift(du,S,1)),(-2,shift(du,O,2)),(2,shift(dv,V)))

def read_family(records):
    return {tuple(r['pair']):{(*t['exponents'],t['G_power']):F(t['coefficient']) for t in r.get('coefficients',[])} for r in records}

def audit(path):
    raw=path.read_bytes();x=json.loads(raw);m,nu,t=(read_family(x['records'][k]) for k in ('mass','nu','t'))
    checks=Counter();skipped=Counter();errors=[]
    def check(name,ok,pair):
        checks[name]+=1
        if not ok:errors.append((name,pair))
    for a,b in ((a,b) for a in sorted({p[0] for p in m}) for b in sorted({p[0] for p in m})):
        p=(a,b);r=(b,a);mp=m[tuple(sorted(p))]
        if p in nu:
            check('euler_nu',tr(nu[p])==add((int(b.split(',')[1]),mp)),p)
        else:skipped['euler_nu']+=1
        if p in nu and r in nu:
            check('mass_derivative_ward',add((1,nu[p]),(1,nu[r]))==ward(mp),p)
        else:skipped['mass_derivative_ward']+=1
        if p in t:
            check('trace_t',not tr(t[p]),p)
        else:skipped['trace_t']+=1
        if p in t and r in t:
            check('skew_t',not add((1,t[p]),(1,t[r])),p)
        else:skipped['skew_t']+=1
    # Nonzero perturbation of the mass derivative must be detected.
    p=next(k for k in nu if nu[k] and (k[1],k[0]) in nu)
    a,b=p;mp=m[tuple(sorted(p))];damaged=add((1,nu[p]),(1,{(0,0,0,0):F(1)}))
    assert tr(damaged)!=add((int(b.split(',')[1]),mp))
    assert add((1,damaged),(1,nu[b,a]))!=ward(mp)
    result=dict(scope='Global exact coefficient identities for reconstructed records only; no missing coefficients filled',fit=x['fit'],holdouts=x['holdouts'],reconstruction=blob(raw),checks=dict(checks),skipped=dict(skipped),detecting_controls={'nu_trace':True,'nu_mass_derivative':True},errors=errors)
    (D/f'global_polynomial_identities_{len(x["fit"])}fit_{len(x["holdouts"])}hold.json').write_bytes(canon(result));print(json.dumps(result,indent=2));assert not errors
if __name__=='__main__':audit(D/sys.argv[1])
