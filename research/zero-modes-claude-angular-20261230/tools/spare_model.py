"""The factorized two-block maps exactly as in `TwoCol.lean`, on numpy arrays, compared with the direct maps of `ang_core`."""
from gen_tables import *
CO=coeffs(); sgn=lambda z:int((z/2).real+(z/2).imag)
KP=lambda o,k:int(CO[o+(0,)][2][k][0].imag!=0)
def dm(M): 
    A=np.zeros((len(M),len(M)),dtype=np.int64)
    for r,row in enumerate(M):
        for q,v in row: A[r,q]=v
    return A
AM={(tw,mu,k,dn):dm(amat(tw,mu,k,dn)) for tw in range(2) for mu in range(6) for k in range(6) for dn in range(2)}
def ax(M,b,v): return np.moveaxis(np.tensordot(M,v,axes=(1,b)),0,b)
def pad(v,n): 
    w=np.zeros((n,)*4,dtype=v.dtype); m=v.shape[0]; w[:m,:m,:m,:m]=v; return w
def half(L,h,k,A,B):
    """X from A = level k, Y from B = level k+1, in base NP[k]; changed pair (2h,2h+1) for X, the other pair for Y"""
    n=NP[k]; a=pad(A,n); b=pad(B,n); s=(2*h,2*h+1); t=(2-2*h,3-2*h)
    def go(v,dn,src,s,lev):
        out=0
        for c,o in L:
            for pp in range(4):
                m0,m1,row=CO[o+(pp,)]; tw=KP(o,src); out=out+c*sgn(row[src][dn])*ax(AM[tw,m0,k,dn],s[0],ax(AM[tw,m1,k,dn],s[1],v))
        P=dm(diag(n,lev,chi)); return out-2*ax(P,s[0],ax(P,s[1],out))
    X=go(a,0,k,s,k+1); Y=go(b,1,k+1,t,k)
    def D4(v):
        for q in range(4): v=ax(dm(diag(n,k+1 if q in s else k,lambda t:1-2*chi(t))),q,v)
        return v
    sg=[]
    for Z in (X,Y):
        w=D4(Z); sg.append(1 if (w==Z).all() else -1); assert (w==sg[-1]*Z).all()
    return X,Y,sg
if __name__=='__main__':
    C,D,kj=point((1,2,3))
    for a in range(3):
        LS=[(1,(e,a,e)) for e in range(3)]; LB=[(x,(a,j,j)) for j,x in enumerate((1,2,3))]
        for f,g in ((('S',6),('S',4)),(('Phi',5),('H3',5))):
            t=0;u=0
            for h in range(2):
                for k in range(6):
                    X,Y,s1=half(LS,h,k,C[f][k],C[f][k+1]); X2,Y2,s2=half(LS,h,k,C[g][k],C[g][k+1]); X3,Y3,s3=half(LB,h,k,C[f][k],C[f][k+1])
                    e=lambda u,v:int((u.astype(object)*v.astype(object)).sum()); t+=e(X+Y,X2+Y2); u+=e(X3+Y3,X2+Y2)
                    if f==('S',6): print(a,h,k,s1,s2,s3,int(np.abs(X3+Y3).max()).bit_length())
            A=two([(1,(1,AX[a],e,e)) for e in range(3)],C[f]);B=two([(1,(1,AX[a],e,e)) for e in range(3)],C[g]);BB=two([(x,(AX[j],1,j,a)) for j,x in enumerate((1,2,3))],C[f])
            print(a,f,g,t,dt2(A,B),'|',u,dt2(BB,B),flush=True)
