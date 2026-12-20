"""Exact sparse Fock operators in the native convention of fixed52_first_jet_control.py (independent of the engine)."""
import numpy as np, hashlib
perm=[[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],list(range(8,16))+list(range(8)),list(range(16))]
sign=[[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],[1]*16,[1]*8+[-1]*8]
def load_seed(path):
    raw=open(path,'rb').read()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0'
    a=np.load(path); return {int(m):(int(r),int(i)) for m,r,i in zip(a['masks'],a['real'],a['imag'])}
def theta(v,a,b):
    k=3*(b//2)+a; odd=b%2; out={}; mask=(1<<(k+odd))-1; bit=1<<k
    for m,(r,i) in v.items():
        s=-1 if (m&mask).bit_count()&1 else 1
        out[m^bit]=(-s*i,s*r) if odd else (s*r,s*i)
    return out
def acc(out,w,c=1,phase=0):
    for m,(r,i) in w.items():
        if phase==1: r,i=-i,r
        elif phase==-1: r,i=i,-r
        x,y=out.get(m,(0,0)); out[m]=(x+c*r,y+c*i)
def clean(w): return {m:z for m,z in w.items() if z!=(0,0)}
def K(w,a,i):
    """native K_{a,i} = I * sum_b gamma_i[b,perm b] t^{a+1}_b t^{a+2}_{perm b}"""
    o={}
    for b in range(16):
        acc(o,theta(theta(w,(a+2)%3,perm[i][b]),(a+1)%3,b),sign[i][b],1)
    return clean(o)
def lin(*parts):
    o={}
    for c,w in parts:
        if c: acc(o,w,c)
    return clean(o)
def inner(u,w):
    r=i=0
    for m,(a,b) in u.items():
        c,e=w.get(m,(0,0)); r+=a*c+b*e; i+=a*e-b*c
    return r,i
