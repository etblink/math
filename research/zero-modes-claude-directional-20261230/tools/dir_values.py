"""All integer pairings: N derivatives, T commutators, V potential operator, K one contraction. Writes checks/directional_values.json."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
D_HERE=Path(__file__).resolve().parent; sys.path.insert(0,str(D_HERE.parents[1]/'zero-modes-claude-mixed-20261230/tools')); sys.path.insert(0,str(D_HERE))
D_LEAN=D_HERE.parent/'lean'; D_CHECKS=D_HERE.parent/'checks'
from dir_core import *
import json
EV=[((0,1,2),1),((1,1,2),2),((0,1,3),1),((1,2,2),0),((1,1,3),2),((0,2,3),1),((1,2,3),0),((1,2,3),1),((2,2,3),0),((1,1,4),0)]
S=lambda p:('S',p); P_=lambda p:('Phi',p); H=lambda p:('H3',p)
PAIR=[(a,S(1)) for a in (S(3),S(5),P_(2),P_(4),H(2),H(4))]+[(a,S(3)) for a in (S(5),P_(2),P_(4),H(2),H(4))]+[(a,S(5)) for a in (P_(2),P_(4),H(2),H(4))]+[(a,H(2)) for a in (P_(2),P_(4),H(4))]+[(a,H(4)) for a in (P_(2),P_(4))]+[(P_(4),P_(2))]
PAIR+=[(a,S(2)) for a in (S(4),S(6),P_(5),H(5))]+[(a,S(4)) for a in (S(6),P_(5),H(5))]+[(a,S(6)) for a in (P_(5),H(5))]+[(P_(5),H(5))]
ODD=[S(1),S(3),S(5),P_(2),P_(4),H(2),H(4)]; EVN=[S(2),S(4),S(6),P_(5),H(5)]
nm=lambda a:a[0][0]+str(a[1])
if __name__=='__main__':
    print(len(PAIR)); N={};T={};V={};bits={}
    pts=[]
    for X,_ in EV:
        if X not in pts: pts.append(X)
    for X in [(1,0,0),(0,1,1),(1,1,1)]+pts:
        C,D,kj=point(X); z=Z(X); s=sum(x*x for x in X); abc=X[0]*X[1]*X[2]
        for b in ODD:
            L=[(X[j]*(s-X[j]**2),j,j) for j in range(3)]
            o=op(L,C[b]); v={k:abc*(24-8*k)*C[b][k]-o[k] for k in o}
            bits[str(X)+nm(b)]=mx(v).bit_length()
            for a in EVN: V[f'{X}|{nm(a)}|{nm(b)}']=dotx(C[a],v)
        for Y,j in EV:
            if Y!=X: continue
            for a,b in PAIR:
                N[f'{X}|{j}|{nm(a)}|{nm(b)}']=dotx(C[a],D[b][j])
                w=lc((1,op(z,kj(j,C[b]))),(-1,kj(j,op(z,C[b]))))
                T[f'{X}|{j}|{nm(a)}|{nm(b)}']=dotx(C[a],w)
        print(X,flush=True)
    print(max(bits.values()),{k:v for k,v in bits.items() if v>44})
    for X,J in (((1,2,4),(0,1)),((1,3,3),(0,))):
        C,DD,kj=point(X); z=Z(X); b=('H3',5)
        for j in J: T[f'{X}|{j}|P5|H5']=dotx(C['Phi',5],lc((1,op(z,kj(j,C[b]))),(-1,kj(j,op(z,C[b])))))
    K={}
    for X,j in EV:
        C,DD,kj=point(X); K[f'{X}|{j}|P3|P2']=dotx(C['Phi',3],kj(j,C['Phi',2]))
    json.dump({'N':N,'T':T,'V':V,'K':K},open(D_CHECKS/'directional_values.json','w'),indent=0,sort_keys=True)
