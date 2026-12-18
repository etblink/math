"""Independent exact support/rank/readback audit of the frozen fixed52 archive.
No imports from archived reconstruction code. Conditional on literal source evaluations.
Usage: python fixed52_global_reconstruction_control.py ARCHIVE.zip
"""
import hashlib, itertools as it, json, sys, zipfile
from fractions import Fraction as F
from math import prod, isqrt
from collections import Counter
from pathlib import Path

ZIP_SHA='049469a0b3fe72849708a001906412efdc8ed965958e4f2302804408eecf2608'
RECON_BLOB='aef623abeed41d60c3c5ce1462c26a4582364964'
FIT='123 001 012 011 111 013 112 023 113 122 134 125 114'.split()
HOLD=['124','223']; PRIME=1000003
# (bosonic degree shift, ordered pairs, color matrix rather than scalar)
KINDS={'mass':(0,False,False),'y':(1,False,False),'v':(3,False,False),
       'tau':(-2,False,False),'beta':(0,True,False),'nu':(0,True,True),'t':(2,True,True)}
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def degree(k):return int(k.split(',')[1])
def invariant_basis(n,mat):
    # n is degree in g=diagonal singular values squared, not degree in X.
    return [(n-2*b-3*c-j,b,c,j) for j in range(3 if mat else 1)
            for b in range(n//2+1) for c in range(n//3+1) if n>=2*b+3*c+j]
def alternate_basis(n,mat):
    if not mat:return [(a,b,n-a-b) for a in range(n+1) for b in range(a+1) if 0<=n-a-b<=b]
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1) if b>=n-a-b]
def points(tag):return tuple(int(c)**2 for c in tag)
def inv(g):return (sum(g),g[0]*g[1]+g[0]*g[2]+g[1]*g[2],prod(g))
def row(g,k,terms):
    s,u,v=inv(g);z=g[k] if k is not None else 1
    return [s**a*u**b*v**c*z**j for a,b,c,j in terms]
def altrow(g,k,terms):
    if k is None:
        return [sum(prod(x**e for x,e in zip(g,p)) for p in set(it.permutations(t))) for t in terms]
    a,b=[g[i] for i in range(3) if i!=k];z=g[k]
    return [z**i*(a**j*b**h+(a**h*b**j if j!=h else 0)) for i,j,h in terms]
def certificate(A):
    """Select independent rows by modular elimination; determinant of selected minor."""
    n=len(A[0]);W=[list(x%PRIME for x in a) for a in A];ids=list(range(len(A)));det=1
    for j in range(n):
        p=next((i for i in range(j,len(W)) if W[i][j]),None)
        if p is None:return None
        W[p],W[j]=W[j],W[p];ids[p],ids[j]=ids[j],ids[p]
        # determinant is of the selected rows in pivot order, not original order.
        v=W[j][j];det=det*v%PRIME;iv=pow(v,-1,PRIME)
        W[j]=[x*iv%PRIME for x in W[j]]
        for i in range(j+1,len(W)):
            c=W[i][j]
            if c:W[i]=[(x-c*y)%PRIME for x,y in zip(W[i],W[j])]
    return {'rows':ids[:n],'det_mod_prime':det,'columns':n}
def det_mod(A):
    W=[list(x%PRIME for x in r) for r in A];n=len(W);det=1
    for j in range(n):
        p=next((i for i in range(j,n) if W[i][j]),None)
        if p is None:return 0
        if p!=j:W[j],W[p]=W[p],W[j];det=-det
        v=W[j][j];det=det*v%PRIME
        for i in range(j+1,n):
            c=W[i][j]*pow(v,-1,PRIME)%PRIME
            if c:W[i]=[(x-c*y)%PRIME for x,y in zip(W[i],W[j])]
    return det%PRIME

def main(path):
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==ZIP_SHA
    assert all(PRIME%p for p in range(2,isqrt(PRIME)+1))
    with zipfile.ZipFile(path) as z:
        def read(n):return json.loads(z.read(n))
        raw=z.read('replay/reconstruction_13fit_2hold.json');assert blob(raw)==RECON_BLOB
        recon=json.loads(raw);assert recon['fit']==FIT and recon['holdouts']==HOLD and recon['complete']
        manifest=read('LITERAL_FIXED52_TRIAL_001.json');assert len(manifest['rows'])==52
        for r in manifest['rows']:
            d=r['power']+(0 if r['seed']=='S' else 3)+2*r['exponents'][0]+4*r['exponents'][1]+6*r['exponents'][2]
            assert r['degree']==d and r['exponents'][2]==0
        keys=sorted({f"{r['width']},{r['degree']}" for r in manifest['rows']});assert len(keys)==16
        data={}
        for tag in FIT+HOLD:
            audit=read(f'replay/full_audit_{tag}.json');assert not audit['errors']
            assert blob(z.read(f'replay/full_audit_{tag}.json'))==recon['inputs'][tag]
            objects={}
            for k in ('static','aggregate','00','11','22'):
                b=z.read(f'replay/canonical_{tag}_{k}.json');assert blob(b)==(audit[k+'_sha'] if k in ('static','aggregate') else audit['diagonal_sha'][k]);objects[k]=json.loads(b)
                assert objects[k]['diag']==list(map(int,tag))
            data[tag]={}
            for name,(shift,ordered,mat) in KINDS.items():
                dct={}
                if mat:
                    for axis,k in enumerate(('00','11','22')):
                        obj=objects[k];assert obj['coord']==[axis,axis]
                        for pair,v in zip(obj['ordered'],obj[name],strict=True):
                            dct[tuple(pair),axis]=F(v)*(int(tag[axis]) if name=='nu' else 1)
                else:
                    obj=objects['static' if name in ('mass','y','v') else 'aggregate']
                    for pair,v in zip(obj['ordered' if ordered else 'sym'],obj[name],strict=True):dct[tuple(pair),None]=F(v)
                data[tag][name]=dct
        plans={};checks=Counter();support=Counter();coeff_count=0
        for name,(shift,ordered,mat) in KINDS.items():
            expected=set(it.product(keys,repeat=2) if ordered else it.combinations_with_replacement(keys,2))
            actual=[tuple(r['pair']) for r in recon['records'][name]];assert len(actual)==len(set(actual)) and set(actual)==expected
            for r in recon['records'][name]:
                p=tuple(r['pair']);d=degree(p[0])+degree(p[1])+shift;assert d==r['degree'] and d>=0
                odd=d%2;assert bool(r.get('parity_zero',False))==bool(odd)
                if odd:assert 'coefficients' not in r;terms=[];coeff=[];support['parity_zero']+=1
                else:
                    support['even_degree']+=1;n=d//2;kind=f'{d}:{"tensor" if mat else "scalar"}'
                    terms=invariant_basis(n,mat);alt=alternate_basis(n,mat);assert len(terms)==len(alt)
                    if kind not in plans:
                        labels=[(tag,k) for tag in FIT for k in (range(3) if mat else (None,))]
                        A=[row(points(tag),k,terms) for tag,k in labels];B=[altrow(points(tag),k,alt) for tag,k in labels]
                        c=certificate(A);a=certificate(B);assert c and a
                        for cert,M in ((c,A),(a,B)):
                            assert det_mod([M[i] for i in cert['rows']])==cert['det_mod_prime']!=0
                            cert['pivot_labels']=[labels[i] for i in cert['rows']]
                        assert recon['designs'][kind]==[len(terms),len(terms)]
                        plans[kind]={'invariant_basis':terms,'alternative_basis':alt,'invariant_minor':c,'alternative_minor':a}
                    allowed=set(terms);seen=set();coeff=[]
                    for t in r['coefficients']:
                        k=(*t['exponents'],t['G_power']);v=F(t['coefficient']);assert k in allowed and k not in seen and v
                        seen.add(k);coeff.append((k,v));coeff_count+=1
                for tag in FIT+HOLD:
                    for k in (range(3) if mat else (None,)):
                        value=sum((v*a for (_,v),a in zip(coeff,row(points(tag),k,[t for t,_ in coeff]))),F(0))
                        assert value==data[tag][name][p,k],(name,p,tag,k)
                        checks['parity' if odd else ('fit' if tag in FIT else 'holdout')]+=1
        assert dict(checks)==recon['checks'] and set(plans)==set(recon['designs'])
        # Detecting controls: duplicate/missing high-degree column, and a perturbed coefficient.
        maxkey='18:tensor';pl=plans[maxkey];labels=[(tag,k) for tag in FIT for k in range(3)]
        M=[row(points(tag),k,pl['invariant_basis']) for tag,k in labels]
        duplicate=[a[:-1]+[a[0]] for a in M];assert certificate(duplicate) is None
        # Withhold both excluded holdouts in every rank calculation; check a nonzero unit perturbation.
        term=pl['invariant_basis'][0];assert any(row(points(t),k,[term])[0] for t in HOLD for k in range(3))
        # Identify whether a 12-fixture design could retain every rank (diagnostic only; no refit).
        removable=[]
        for drop in FIT:
            ok=True
            for kind,pl in plans.items():
                mat=kind.endswith('tensor');L=[(tag,k) for tag in FIT if tag!=drop for k in (range(3) if mat else (None,))]
                if certificate([row(points(tag),k,pl['invariant_basis']) for tag,k in L]) is None:ok=False;break
            if ok:removable.append(drop)
        return {'scope':'Exact conditional polynomial uniqueness and archived value readback, not independent regeneration of all source evaluations',
                'archive_sha256':ZIP_SHA,'reconstruction_blob':RECON_BLOB,'prime':PRIME,'fit':FIT,'excluded_holdouts':HOLD,
                'row_count':52,'sections':keys,'record_support':dict(support),'nonzero_coefficients':coeff_count,
                'value_comparisons':dict(checks),'design_count':len(plans),'designs':plans,'removable_fit_fixtures_without_rank_loss_mod_prime':removable,
                'negative_controls':{'duplicated_column_rejected':True,'unit_coefficient_perturbation_detected_on_holdouts':True},'all_passed':True}
if __name__=='__main__':print(json.dumps(main(sys.argv[1]),indent=2))
