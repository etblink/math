"""The tables `Sk`, `R`, `un` (BlockArrays), `ctL`, `msL` (BlockPairs), `GP`, `GQ` (ArrayEval). Checks that the files contain them; `--print` shows them."""
import sys
from blocks import *
out=[]
out.append("def Sk : ℕ → List (Fin 8 × Fin 8)")
for k in range(7): out.append(f"  | {k} => ["+", ".join(f"({a}, {b})" for a,b in Ns[k])+"]")
out.append("  | _ => []")
def row(m): return "["+", ".join(f"({q}, {v})" for q,v in m)+"]"
out.append("/-- The nine integer matrices, by colour, position of the label in `(8, 7, 0)` and block occupation. -/")
out.append("def R : ℕ → ℕ → ℕ → Mat")
for a in range(3):
    for x in range(3):
        for k in range(7):
            out.append(f"  | {a}, {x}, {k} => ["+", ".join(row(m) for m in RR[x,a,k])+"]")
out.append("  | _, _, _ => []")
out.append("/-- The unit: `true` for `i`. -/")
out.append("def un : ℕ → ℕ → ℕ → Bool")
for a in range(3):
    for x in range(3):
        l=[k for k in range(7) if U[x,a,k]==1]
        if l: out.append(f"  | {a}, {x}, k => "+" || ".join(f"Nat.beq k {k}" for k in l))
out.append("  | _, _, _ => false")
TXT=[("BlockArrays","\n".join(out))]

C=[];M=[]
code={0:0,2:1,-2:2,2j:3,-2j:4}
for a in range(3):
    for x,i in enumerate(AX):
        for h in range(2):
            v=None
            for b in range(4):
                n=0; ms=None
                for t1 in range(8):
                    for t2 in range(8):
                        t=[0]*8; t[2*b],t[2*b+1]=t1,t2; z=mk(t); tot=0
                        for pp in (2*h,2*h+1):
                            T=m.term(p,s,i,a,2*b+8*(pp//2)+pp%2); z2=z^T[2]; tot+=m.scalar_amp(T,z)*I[(Om(z)-Om(z2))%4]
                            ms=tuple(sum(((T[2]>>V[2*b+u][y])&1)<<y for y in range(3)) for u in range(2))
                        n+=code[tot]*5**(8*t1+t2)
                assert v in (None,(n,ms)); v=(n,ms)
            C.append(v[0]); M.append(v[1])
TXT.append(("BlockPairs","def ctL : List ℕ := ["+", ".join(map(str,C))+"]")); TXT.append(("BlockPairs","def msL : List (ℕ × ℕ) := ["+", ".join(f"({a}, {b})" for a,b in M)+"]"))
P=["def GP : ℕ → ℕ → ℕ → List Grp"];Q=["def GQ : ℕ → ℕ → ℕ → List Grp"]
for a in range(3):
    for x in range(3):
        for k in range(7):
            g={}
            for r,row in enumerate(RR[x,a,k]):
                for q,v in row: g.setdefault((v,abs(r-q),r>=q),[]).append(q)
            f=lambda s:"["+", ".join(f"({d}, {'true' if up else 'false'}, {sorted(S)})" for (v,d,up),S in sorted(g.items()) if v==s)+"]"
            P.append(f"  | {a}, {x}, {k} => {f(1)}"); Q.append(f"  | {a}, {x}, {k} => {f(-1)}")
P.append("  | _, _, _ => []");Q.append("  | _, _, _ => []")
TXT.append(("ArrayEval","\n".join(P)))
TXT.append(("ArrayEval","\n".join(Q)))

for f,t in TXT:
    if '--print' in sys.argv: print(f"-- {f}\n{t}")
    src=[l.strip() for l in (LEAN/f"{f}.lean").read_text().splitlines()]
    miss=[l for l in t.splitlines() if l.strip() and l.strip() not in src]
    assert not miss,(f,miss[0][:200])
print("tables equal")
