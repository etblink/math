"""Exact translation of the native orderedH3Tensor (BFSSFixed52PolynomialCores.lean) at a coordinate x[i][a]."""
from fractions import Fraction as F
import itertools
C3=range(3); S9=range(9)
def cube(x):
    U={}
    for a,b,c in itertools.product(C3,C3,C3):
        for i,j,k in itertools.product(S9,S9,S9):
            v=(x[i][a]*x[j][b]*x[k][c]+x[i][a]*x[j][c]*x[k][b]+x[i][b]*x[j][a]*x[k][c]
               +x[i][b]*x[j][c]*x[k][a]+x[i][c]*x[j][a]*x[k][b]+x[i][c]*x[j][b]*x[k][a])
            if v: U[(a,b,c),(i,j,k)]=F(v)
    return U
def trace_ins(T,I):
    # T keyed ((a,b,c),p); traceInsertion over first triple with index set I
    tr={}
    for (abc,p),v in T.items():
        a,b,c=abc
        if a==b: tr[(c,p)]=tr.get((c,p),0)+v
    out={}
    for (c,p),v in tr.items():
        if v==0: continue
        for a in I:   # delta a b * tr(c)  -> (a,a,c); delta a c * tr(b) -> (a,b,a) with b=c-slot; delta b c * tr(a) -> (a,b,b)
            for key in (((a,a,c),p),((a,c,a),p),((c,a,a),p)):
                out[key]=out.get(key,0)+v
    return {k:v for k,v in out.items() if v}
def swap(T): return {(p,abc):v for (abc,p),v in T.items()}
def ordered(x):
    U=cube(x); TU=trace_ins(U,C3)
    W={k:5*U.get(k,0)-TU.get(k,0) for k in set(U)|set(TU)}
    W={k:v for k,v in W.items() if v}
    return swap(trace_ins(swap(W),S9))
