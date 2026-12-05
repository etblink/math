from pathlib import Path
exec(Path(__file__).with_name('fiber_holdouts.py').read_text().split('rng=np.random.default_rng')[0])
from collections import Counter
rng=np.random.default_rng(4122026); G=gammas(8); seen=set(); counts=Counter(); failures=[]
# Independently chosen top coordinates, one chosen nonzero lower norm shell per value.
for b in [7,11,13,17,19,23,25,27,29,31,32,33,35,37]:
    V=vshell(8,b)
    for trial in range(5):
        v=V[rng.integers(len(V))]; u=rng.integers(-4,5,size=8,dtype=np.int64); x=np.r_[u,v]
        r=one_fiber(8,G,x); key=(r['n'],tuple(r['y']))
        if key in seen:continue
        seen.add(key);counts[b]+=1
        if r['max_residual']:failures.append(r);break
    vshell.cache_clear()
    if failures:break
print(json.dumps(dict(checked=len(seen),bottom_norm_counts=counts,failures=failures),indent=2))
# Negative control: keep complete fiber cardinalities, exchange antipodal source points.
n=1; S=shell(16,n); Y=np.einsum('bi,kij,bj->bk',S,G,S); Ybad=Y.copy()
inds0=np.where(np.abs(S[:,0])==1)[0];inds1=np.where(np.abs(S[:,8])==1)[0]
Ybad[inds0],Ybad[inds1]=Y[inds1].copy(),Y[inds0].copy()
assert Counter(map(tuple,Y))==Counter(map(tuple,Ybad))
for key in set(map(tuple,Ybad)):
    V=S[np.all(Ybad==key,axis=1)]; F=np.eye(16,dtype=np.int64)+np.einsum('k,kij->ij',np.array(key),G)
    print('negative_control',key,'count',len(V),'residual',np.max(np.abs(16*(V.T@V)-len(V)*F)))
