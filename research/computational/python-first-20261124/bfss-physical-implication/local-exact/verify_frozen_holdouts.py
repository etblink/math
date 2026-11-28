"""Compare independently evaluated held-out occupation receipts against frozen predictions.
Does not solve a coefficient system. No comparison to historical polynomial data.
"""
import json,sys
from fractions import Fraction as F
from reconstruct_full_sections import D,FIT,HOLD,FAMILIES,blob,canon,load

def verify(path,expected,tags):
    raw=path.read_bytes();assert blob(raw)==expected
    x=json.loads(raw);assert x['fit']==FIT and x['holdouts']==HOLD
    assert tags and len(set(tags))==len(tags) and set(tags)<=set(HOLD)
    for t,h in x['fit_audit_pins'].items():assert blob((D/f'full_audit_{t}.json').read_bytes())==h
    fit=(D/'reconstruction_13fit_0hold.json').read_bytes();assert blob(fit)==x['fit_reconstruction_blob']
    summary={}
    for t in tags:
        values,sym,ordered,audit=load(t);pred=x['predictions'][t]
        assert sym==pred['sym'] and ordered==pred['ordered'] and audit['diag']==pred['diag']
        checks={};errors=[]
        for fam,(_,parity,tensor) in FAMILIES.items():
            keys=ordered if fam in ('beta','nu','t') else sym
            assert len(values[fam])==len(pred['values'][fam])==len(keys)
            n=z=0
            for p,v,w in zip(keys,values[fam],pred['values'][fam]):
                d,e=[int(k.split(',')[1]) for k in p];zero=(d+e)%2!=parity
                a=list(v) if tensor else [v];b=list(map(F,w)) if tensor else [F(w)]
                assert len(a)==len(b)==(3 if tensor else 1)
                if a!=b or (zero and any(a)):errors.append([fam,p])
                if zero:z+=len(a)
                else:n+=len(a)
            checks[fam]={'nonparity':n,'parity':z}
        assert sum(x['nonparity'] for x in checks.values())==1168
        assert sum(x['parity'] for x in checks.values())==1168
        assert not errors,errors
        summary[t]={'audit_blob':blob((D/f'full_audit_{t}.json').read_bytes()),'checks':checks,'errors':errors}
    result=dict(scope='Exact prediction comparisons with frozen fit; no refitting',prediction_blob=expected,fit_reconstruction_blob=x['fit_reconstruction_blob'],holdouts=tags,results=summary)
    out=D/f'frozen_holdout_verification_{len(tags)}.json';out.write_bytes(canon(result));print(json.dumps(result,indent=2))
if __name__=='__main__':verify(D/sys.argv[1],sys.argv[2],sys.argv[3].split(','))
