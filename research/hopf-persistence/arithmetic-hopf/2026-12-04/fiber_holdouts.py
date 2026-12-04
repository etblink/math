# Import definitions without executing the shell sweep.
from pathlib import Path
exec(Path(__file__).with_name('shell_audit.py').read_text().split('rows=[]; checks=0; frames=0')[0])
from functools import lru_cache
@lru_cache(None)
def vshell(d,k):
    if k==0: return np.zeros((1,d),dtype=np.int64)
    return shell(d,k)

def one_fiber(d,G,x):
    n=int(x@x); y=np.einsum('i,kij,j->k',x,G,x); h=int(y[-1]); den=n-h
    if den==0: return None
    A=np.einsum('i,ijk->jk',y[:-1],G[:d,:d,d:]); V=vshell(d,den//2)
    U=V@A.T; ok=np.all(U%den==0,axis=1); V=V[ok]; U=U[ok]//den
    S=np.concatenate((U,V),axis=1); N=len(S)
    assert N>0 and np.any(np.all(S==x,axis=1))
    assert np.all(np.sum(S*S,axis=1)==n)
    H=np.einsum('k,kij->ij',y,G); E=2*d*(S.T@S)-N*(n*np.eye(2*d,dtype=np.int64)+H)
    return dict(d=d,n=n,y=y.tolist(),x=x.tolist(),size=N,max_residual=int(np.max(np.abs(E))),rank=int(np.linalg.matrix_rank(S)),bottom_squared=den//2,gram=(S.T@S).tolist())
rng=np.random.default_rng(92026); out=[]; checked=0
for d in [2,4,8]:
    G=gammas(d); cnt=0
    for k in range(250):
        x=rng.integers(-2,3,size=2*d,dtype=np.int64)
        if not np.any(x) or not np.any(x[d:]):continue
        # cap enumeration and test a genuinely distinct direction
        if x[d:]@x[d:]>23:continue
        r=one_fiber(d,G,x);cnt+=1
        if r['max_residual']:
            out.append(r);break
    checked+=cnt;print('d',d,'checked',cnt,'counterexample', bool(out and out[-1]['d']==d),flush=True)
print(json.dumps({'checked':checked,'counterexamples':out},indent=2))
