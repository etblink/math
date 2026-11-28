"""Freeze exact held-out values from the completed 13-fit reconstruction.
Does not read holdout receipts, fit new coefficients, or qualify the final integral.
"""
import json, sys
from fractions import Fraction as F
from reconstruct_full_sections import D, FIT, HOLD, FAMILIES, blob, canon, fmt, designrow

def freeze(fit_path):
    raw=fit_path.read_bytes();x=json.loads(raw)
    assert x['fit']==FIT and x['holdouts']==[] and not x['complete']
    assert not x['deficient_sections'] and all(a==b for a,b in x['designs'].values())
    assert set(x['inputs'])==set(FIT)
    for tag,h in x['inputs'].items():
        assert blob((D/f'full_audit_{tag}.json').read_bytes())==h
    assert set(x['records'])==set(FAMILIES)
    keys=[f'{w},{d}' for w in range(2) for d in range(1,9)]
    sym=[[k,l] for i,k in enumerate(keys) for l in keys[i:]]
    ordered=[[k,l] for k in keys for l in keys]
    def predictions(tag):
        out={};nonpar=par=0
        for fam,(shift,parity,tensor) in FAMILIES.items():
            rows=x['records'][fam];pairs=ordered if fam in ('beta','nu','t') else sym
            assert [r['pair'] for r in rows]==pairs
            vals=[]
            for r in rows:
                d,e=[int(k.split(',')[1]) for k in r['pair']]
                assert r['degree']==d+e+shift
                z=(d+e)%2!=parity;assert bool(r.get('parity_zero'))==z
                terms=r.get('coefficients',[]);assert not(z and terms)
                coeff=[F(t['coefficient']) for t in terms]
                basis=[(*t['exponents'],t['G_power']) for t in terms]
                axes=range(3) if tensor else [None]
                v=[fmt(sum((a*b for a,b in zip(designrow(tag,basis,i),coeff)),F(0))) for i in axes]
                if z:par+=len(v)
                else:nonpar+=len(v)
                vals.append(v if tensor else v[0])
            out[fam]=vals
        assert nonpar==1168 and par==1168
        return dict(diag=list(map(int,tag)),sym=sym,ordered=ordered,values=out,nonparity_values=nonpar,parity_values=par)
    pred=dict(scope='Frozen predictions from 13 fit fixtures only; no holdout receipts read',fit=FIT,holdouts=HOLD,fit_reconstruction_blob=blob(raw),fit_audit_pins=x['inputs'],predictions={tag:predictions(tag) for tag in HOLD})
    p=D/'frozen_holdout_predictions_13fit.json';p.write_bytes(canon(pred));print(p.name,blob(p.read_bytes()))
if __name__=='__main__':freeze(D/sys.argv[1])
