from pathlib import Path
exec(Path(__file__).with_name('shell_audit.py').read_text().split('rows=[]; checks=0; frames=0')[0])
# Transcribed independently from the literal perm/sign arrays in
# SU2RealGammaProbe.lean, Git blob b9b8192055c70f0d001d7982669b9823c55562ed.
perm=np.array([
[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],
[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],
[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],
[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],
[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],
[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],
[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],
[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],list(range(16))])
sign=np.array([
[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],
[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],
[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],
[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],
[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],
[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],
[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],
[1]*16,[1]*8+[-1]*8])
G=np.zeros((9,16,16),dtype=np.int64)
for i in range(9):G[i,np.arange(16),perm[i]]=sign[i]
assert np.array_equal(G,gammas(8))
A=G[:8,:8,8:]; T=A[:,:,0].T
assert np.array_equal(T.T@T,np.eye(8,dtype=np.int64))
L=np.einsum('ik,klm->ilm',T,A)
E=np.eye(8,dtype=np.int64)
assert np.array_equal(L[0],E)
assert np.array_equal(L[:,:,0].T,E)
for i in range(1,8):assert np.array_equal(L[i]@L[i],-E)
# Find associativity failure, while left and right identity are retained.
for i,j,k in product(range(1,8),repeat=3):
    left=np.einsum('l,lmn,n->m',L[i]@E[:,j],L,E[:,k]);right=L[i]@L[j]@E[:,k]
    if not np.array_equal(left,right):
        assoc=(i,j,k,left.tolist(),right.tolist());break
print(json.dumps(dict(source_matrix_entries=9*16*16,source_words_match=True,unit_basis_crosswalk=T.tolist(),first_nonassociativity=assoc),indent=2))
