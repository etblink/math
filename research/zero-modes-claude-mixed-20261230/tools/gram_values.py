"""Exact Gram sums at ten integer points, for `gen_points.py` and `gen_mixed_moments.py`; writes `gram_values.json` (a few minutes).

First the arrays u_{cd} of the H3 source: divisibility, the size bound 60, and the balance that gives sum_i r_i w = 3328 u_{cd}.
"""
from blocks import *
import time
pd=1344*3360; UU={}
for c in range(3):
    g=gg(c)
    for d in range(3):
        if c==d: continue
        x=rr(c,d,c,g); assert all((x[k]%pd==0).all() for k in x); u={k:x[k]//pd for k in x}; UU[c,d]=u
        r=[rr(c,d,y,w1) for y in range(3)]; z=lc((1,r[c]),(-416,u)); i,j=[y for y in range(3) if y!=c]
        assert mx(u)<=60 and sum(dot(k,z,z)+16*dot(k,r[i],z)+8*dot(k,r[i],r[i])+56*dot(k,r[i],r[j]) for k in range(7))==0,(c,d)
def main():
    pts=[(1,0,0),(0,1,1),(1,1,1),(0,1,2),(1,1,2),(0,1,3),(1,2,2),(1,1,3),(0,2,3),(1,2,3)]
    def tz(X,d,c): return X[c]*(10*X[d]**2-2*sum(a*a for a in X)-4*X[c]**2)
    def dotk(k,u,v): 
        a=u[k].ravel();b=v[k].ravel()
        # exact via splitting
        m=1<<24; a0=a%m;a1=a//m;b0=b%m;b1=b//m
        f=lambda x,y:int((x*y).sum()) if False else sum(int(s) for s in np.add.reduceat(x*y,np.arange(0,len(x),4096)))
        return f(a0,b0)+m*(f(a0,b1)+f(a1,b0))+m*m*f(a1,b1)
    res={};maxb={}
    for P in pts:
        t0=time.time()
        Z=[(P[x],x,x) for x in range(3)]; s=sum(a*a for a in P)
        ch={}
        z1=op(Z,w1); z3=op(Z,op(Z,z1)); acc=lc((40*s,z1),(-1,z3))
        for d,c in ((0,1),(0,2),(1,2)):
            T=[(P[d],d,c),(-P[c],c,d)]
            acc=lc((1,acc),(-1,scal(S((d,c)),op(T,op(T,z1)))))
        H=lc(*[(tz(P,d,c),UU[c,d]) for c in range(3) for d in range(3) if c!=d])
        for n,v,m in (('S',w1,8),('P',acc,5),('H',H,5)):
            L=[v]
            for _ in range(m): L.append(op(Z,L[-1]))
            ch[n]=L
        maxb[P]={n:[int(np.ceil(np.log2(mx(v)+1))) for v in ch[n]] for n in ch}
        r={}
        for k in range(7):
            q={}
            q['SS']=[dotk(k,ch['S'][6],ch['S'][8]),dotk(k,ch['S'][8],ch['S'][8])]
            for g in 'PH':
                q['S'+g]=[dotk(k,ch['S'][t],ch[g][0]) for t in (1,3,5,7)]+[dotk(k,ch['S'][t-5],ch[g][5]) for t in (9,11,13)]
            for f,g in ('PP','PH','HH'):
                q[f+g]=[dotk(k,ch[f][t],ch[g][0]) for t in (0,2,4)]+[dotk(k,ch[f][t-5],ch[g][5]) for t in (6,8,10)]
            r[k]=q
        res[P]=r; print(P,maxb[P],round(time.time()-t0,1),flush=True)
    json.dump({str(P):res[P] for P in res},open(HERE/'gram_values.json','w'))
if __name__=='__main__': main()
