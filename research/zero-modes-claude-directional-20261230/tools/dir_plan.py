"""Which points and directions determine a table entry of each weight (exact ranks)."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
D_HERE=Path(__file__).resolve().parent; sys.path.insert(0,str(D_HERE.parents[1]/'zero-modes-claude-mixed-20261230/tools')); sys.path.insert(0,str(D_HERE))
D_LEAN=D_HERE.parent/'lean'; D_CHECKS=D_HERE.parent/'checks'
from dir_values import *
from itertools import product
from functools import cache
def rank(M):
    M=[[F(x) for x in r] for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(r+1,len(M)):
            if M[i][c]!=0:
                q=M[i][c]/M[r][c]; M[i]=[a-q*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
pl=lambda m:[(i,j,m-i-j) for i in range(1,m+1) for j in range(m-i,-1,-1) if j>=m-i-j]
pm=lambda t,X:X[0]**(2*t[0])*(X[1]**(2*t[1])*X[2]**(2*t[2])+X[1]**(2*t[2])*X[2]**(2*t[1]))
sw=lambda X,j:(X if j==0 else (X[1],X[0],X[2]) if j==1 else (X[2],X[1],X[0]))
idx=lambda n:[(a,b,c) for c in range(n//3+1) for b in range((n-3*c)//2+1) for a in [n-3*c-2*b]]
em=lambda t,X:inv(X)[0]**t[0]*inv(X)[1]**t[1]*inv(X)[2]**t[2]
base=[((1,0,0),()),((0,1,1),()),((1,1,1),()),((0,1,2),(1,)),((1,1,2),(2,)),((0,1,3),(1,)),((1,2,2),(0,)),((1,1,3),(2,)),((0,2,3),(1,)),((1,2,3),(0,1))]
ys=[Y for Y in product(range(5),repeat=3) if Y[0]<=Y[1]<=Y[2]]
def need(m,L):
    tr=[[sum(pm(t,sw(Y,j)) for j in range(3)) for t in pl(m)] for Y in ys]
    r0=rank(tr); out=[r0]
    for P,J in L:
        for j in J: tr.append([pm(t,sw(P,j)) for t in pl(m)])
        out.append(rank(tr))
    return len(pl(m)),out
XT=[((1,2,4),0),((1,2,4),1),((1,3,3),0)]
VP=[(0,1,1),(1,1,1),(0,1,2),(1,1,2),(0,1,3),(1,2,2),(1,1,3),(0,2,3),(1,2,3),(2,2,3),(1,1,4)]
@cache
def zset(m):
    tr=[[sum(pm(t,sw(Y,j)) for j in range(3)) for t in pl(m)] for Y in ys]; r=rank(tr); Z=[]
    for X,j in EV+XT:
        if r==len(pl(m)): break
        q=rank(tr+[[pm(t,sw(X,j)) for t in pl(m)]])
        if q>r: tr.append([pm(t,sw(X,j)) for t in pl(m)]); r=q; Z.append((X,j))
    assert r==len(pl(m)); return Z
@cache
def yset(m):
    r=0;tr=[];Y=[]
    for X in sorted(ys,key=lambda y:(sum(y),y)):
        if X==(0,0,0): continue
        row=[sum(pm(t,sw(X,j)) for j in range(3)) for t in pl(m)]
        if rank(tr+[row])>r: tr.append(row); r+=1; Y.append(X)
    return Y
@cache
def vset(M):
    tr=[];r=0;Z=[]
    for X in [(1,0,0)]+VP:
        row=[em(t,X) for t in idx(M)]
        if rank(tr+[row])>r: tr.append(row); r+=1; Z.append(X)
    assert r==len(idx(M)); return Z
