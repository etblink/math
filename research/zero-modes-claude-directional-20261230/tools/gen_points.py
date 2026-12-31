"""Writes lean/Dir*.lean: stored arrays, their checks and the pairings at each integer point. Usage: gen_points.py [output directory]"""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
D_HERE=Path(__file__).resolve().parent; sys.path.insert(0,str(D_HERE.parents[1]/'zero-modes-claude-mixed-20261230/tools')); sys.path.insert(0,str(D_HERE))
D_LEAN=D_HERE.parent/'lean'; D_CHECKS=D_HERE.parent/'checks'
from dir_plan import *
import json
OUT=Path(sys.argv[1]) if __name__=='__main__' and len(sys.argv)>1 else D_LEAN; HAVE={(0,1,1),(1,1,1),(0,1,2),(1,1,2),(0,1,3),(1,2,2),(1,1,3),(0,2,3),(1,2,3)}
D=json.load(open(D_CHECKS/'directional_values.json')); FM={'S':'.S','P':'.Phi','H':'.H3'}
def task():
    T={X:dict(n=[],t=[],v=[],k=[]) for X in VP+[(1,2,4),(1,3,3)]}
    for a,b in PAIR:
        a,b=nm(a),nm(b); w=dict(S=0,P=3,H=3); m=(w[a[0]]+int(a[1:])+w[b[0]]+int(b[1:]))//2
        for X,j in zset(m):
            if (a,b)==('P4','P2'): T[X]['k'].append((j,'P3','P2'))
            else: T[X]['n'].append((j,a,b))
        for X,j in zset(m+1): T[X]['t'].append((j,a,b))
    for a in EVN:
        for b in ODD:
            for X in vset((deg(a)+deg(b)+3)//2):
                if X!=(1,0,0): T[X]['v'].append((nm(a),nm(b)))
    return T
def vpar(X):
    s=sum(x*x for x in X); o=X[0]*X[1]*X[2]; L=[X[j]*(s-X[j]**2) for j in range(3)]; m=2 if X==(2,2,3) else 1
    return o//m,[l//m for l in L],m
co=lambda f:f'({FM[f[0]]}, {f[1:]})'
def gen(X):
    T=task()[X]; tag=''.join(map(str,X)); XX='!['+', '.join(map(str,X))+']'; L=[]; done={}
    def arr(n,exprs,chk,stm,prf):
        for k in range(7): L.append(f'store {n}_{k} := {exprs(k)}')
        L.append(f'noncomputable def {n} : ℕ → ℕ | 0 => {n}_0 | 1 => {n}_1 | 2 => {n}_2 | 3 => {n}_3 | 4 => {n}_4 | 5 => {n}_5 | 6 => {n}_6 | _ => 0')
        L.append(f'theorem k{n} : {chk} = true := by decide +kernel'); L.append(f'theorem r{n} : StA ({stm}) {n} := {prf}')
    P=f'FCP.BlockArrays.P{tag}'
    def c(f):
        n='c'+f
        if n in done: return done[n]
        F,p=f[0],int(f[1:]); done[n]=n
        old={'P0':('A','a',lambda:f'fun k hk => A_rep hk (all7 (P := fun k => pA {XX} k ({P}.A k) = true) '),'H0':('D','d',lambda:f'fun k hk => D_rep hk (all7 (P := fun k => pD {XX} k ({P}.D k) = true) '),
             'P5':('C','c',lambda:f'fun k hk => Z_rep hk (all7 (P := fun k => pA {XX} k ({P}.A k) = true) '+' '.join(f'{P}.a{k}' for k in range(7))+f' k hk) (all7 (P := fun k => pD {XX} k ({P}.D k) = true) '+' '.join(f'{P}.d{k}' for k in range(7))+f' k hk) (all7 (P := fun k => pZ {XX} k ({P}.A k) ({P}.D k) 5 1 ({P}.C k) = true) '),
             'H5':('E','e',lambda:f'fun k hk => Z_rep hk (all7 (P := fun k => pA {XX} k ({P}.A k) = true) '+' '.join(f'{P}.a{k}' for k in range(7))+f' k hk) (all7 (P := fun k => pD {XX} k ({P}.D k) = true) '+' '.join(f'{P}.d{k}' for k in range(7))+f' k hk) (all7 (P := fun k => pZ {XX} k ({P}.A k) ({P}.D k) 5 2 ({P}.E k) = true) ')}
        if f=='S0': L.append(f'noncomputable def cS0 : ℕ → ℕ := fun k => XX k\ntheorem rcS0 : StA (ca (.S, 0) {XX}) cS0 := StA.seed _')
        elif X in HAVE and f in old:
            u,l,h=old[f]; L.append(f'noncomputable def {n} : ℕ → ℕ := {P}.{u}'); L.append(f'theorem r{n} : StA (ca {co(f)} {XX}) {n} := '+h()+' '.join(f'{P}.{l}{k}' for k in range(7))+' k hk)')
        elif f in('P0','H0'):
            e=(lambda k:f'phN {XX} {k} (XX {k})') if F=='P' else (lambda k:f'h3N {XX} {k}'); g='pA' if F=='P' else 'pD'
            for k in range(7): L.append(f'store {n}_{k} := {e(k)}')
            L.append(f'noncomputable def {n} : ℕ → ℕ | 0 => {n}_0 | 1 => {n}_1 | 2 => {n}_2 | 3 => {n}_3 | 4 => {n}_4 | 5 => {n}_5 | 6 => {n}_6 | _ => 0')
            for k in range(7): L.append(f'theorem k{n}{k} : {g} {XX} {k} {n}_{k} = true := by decide +kernel')
            L.append(f'theorem r{n} : StA (ca {co(f)} {XX}) {n} := fun k hk => {"A" if F=="P" else "D"}_rep hk (all7 (P := fun k => {g} {XX} k ({n} k) = true) '+' '.join(f'k{n}{k}' for k in range(7))+' k hk)')
        else:
            q=c(F+str(p-1)); arr(n,lambda k:f'ap (zL {XX}) {k} ({q} {k})',f'opC (zL {XX}) {q} {n}',f'ca {co(f)} {XX}',f'StA.c r{q} k{n}')
        return n
    def K(j,f):
        n=f'K{j}{f}'
        if n not in done:
            q=c(f); done[n]=n; arr(n,lambda k:f'ap (kL {j}) {k} ({q} {k})',f'opC (kL {j}) {q} {n}',f'fun k => opT (kL {j}) k (ca {co(f)} {XX} k)',f'r{q}.op k{n}')
        return n
    def d(j,f):
        n=f'd{j}{f}'; F,p=f[0],int(f[1:])
        if n in done: return n
        if f=='S1':
            q=K(j,'S0'); done[n]=n; L.append(f'noncomputable def {n} : ℕ → ℕ := {q}\ntheorem r{n} : StA (dz .S {XX} {j} 1) {n} := StA.d0 r{q}')
        elif f=='H0':
            done[n]=n; arr(n,lambda k:f'cb {k} (dhL {XX} {j} {k})',f'dhC {XX} {j} {n}',f'dz .H3 {XX} {j} 0',f'StA.dh k{n}')
        else:
            g=F+str(p-1); q=K(j,g); e=d(j,g); done[n]=n
            arr(n,lambda k:f'cb {k} [(1, {q} {k}), (1, ap (zL {XX}) {k} ({e} {k}))]',f'dC {XX} {q} {e} {n}',f'dz {FM[F]} {XX} {j} {p}',f'StA.d r{q} r{e} k{n}')
        return n
    def W(j,f):
        n=f'w{j}{f}'
        if n not in done:
            q=K(j,f); e=K(j,f[0]+str(int(f[1:])+1)); done[n]=n
            arr(n,lambda k:f'cb {k} [(1, ap (zL {XX}) {k} ({q} {k})), (-1, {e} {k})]',f'wC {XX} {q} {e} {n}',f'wz {co(f)} {XX} {j}',f'StA.w r{q} r{e} k{n}')
        return n
    o,l,mm=vpar(X); LL='['+', '.join(f'({x}, {j}, {j})' for j,x in enumerate(l))+']'
    big=X in {(1,2,3),(2,2,3),(1,1,4)}  # larger coefficients need the smaller input bound
    def Vv(f):
        n=f'v{f}'
        if n not in done:
            q=c(f); done[n]=n
            arr(n,lambda k:f'cb {k} [({o*(24-8*k)}, {q} {k}), (-1, ap {LL} {k} ({q} {k}))]',f'vaD 40 {o} {LL} {q} {n}' if big else f'vaC {o} {LL} {q} {n}',f'va {o} {LL} {co(f)} {XX}',f'r{q}.vb k{n}' if big else f'r{q}.va k{n}')
        return n
    for j,a,b in T['n']:
        x,y=c(a),d(j,b); v=D['N'][f'{X}|{j}|{a}|{b}']; L.append(f'theorem n_{a}_{b}_{j} : tD (ca {co(a)} {XX}) (dz {FM[b[0]]} {XX} {j} {b[1:]}) = {v} := r{x}.dot r{y} (by decide +kernel : dtC {x} {y} ({v}) = true)')
    for j,a,b in T['k']:
        x,y=c(a),K(j,b); v=D['K'][f'{X}|{j}|{a}|{b}']; L.append(f'theorem k_{a}_{b}_{j} : tD (ca {co(a)} {XX}) (fun k => opT (kL {j}) k (ca {co(b)} {XX} k)) = {v} := r{x}.dot r{y} (by decide +kernel : dtC {x} {y} ({v}) = true)')
    for j,a,b in T['t']:
        x,y=c(a),W(j,b); v=D['T'][f'{X}|{j}|{a}|{b}']; L.append(f'theorem t_{a}_{b}_{j} : tD (ca {co(a)} {XX}) (wz {co(b)} {XX} {j}) = {v} := r{x}.dot r{y} (by decide +kernel : dtC {x} {y} ({v}) = true)')
    for a,b in T['v']:
        x,y=c(a),Vv(b); v=D['V'][f'{X}|{a}|{b}']; assert v%mm==0; v//=mm
        L.append(f'theorem v_{a}_{b} : tD (ca {co(a)} {XX}) (va {o} {LL} {co(b)} {XX}) = {v} := r{x}.dot r{y} (by decide +kernel : dtC {x} {y} ({v}) = true)')
    na=len([n for n in done if n[0]!='c' or X not in HAVE or n not in('cP0','cH0','cP5','cH5','cS0')]); nd=sum(map(len,T.values()))
    imp='import DirEval\n'+(f'import Point{tag}\n' if X in HAVE else 'import PointEval\n')
    head=imp+f"""
/-! LOCAL CANDIDATE, not qualified. Generated by `tools/gen_points.py`. Pairings of core arrays at the integer point {X}: derivatives (`n_`),
contractions (`k_`), commutators (`t_`), potential operator (`v_`). {na} arrays, {nd} pairings. The stored arrays are written by `store` (kernel evaluation,
not trusted) and checked here. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace FCP.BlockArrays.D{tag}

open FCP.BFSSFixed52 FCP.BlockArrays FCP.DigitArrays FCP.WardDiag

"""
    open(f'{OUT}/Dir{tag}.lean','w').write(head+'\n'.join(L)+'\nend FCP.BlockArrays.D'+tag+'\n'); print(tag,na,nd)
if __name__=='__main__':
    for X in VP+[(1,2,4),(1,3,3)]: gen(X)
