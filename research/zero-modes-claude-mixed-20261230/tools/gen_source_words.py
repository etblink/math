"""The words of the coefficients of Phi and H3 (`phC`, `h3C` and the two theorems of SourceWords.lean). Checks that the file contains them."""
from itertools import product
mons3=[(3,0,0),(2,1,0),(2,0,1),(1,2,0),(1,1,1),(1,0,2),(0,3,0),(0,2,1),(0,1,2),(0,0,3)]
T={m:[] for m in mons3}
ex=lambda *a:tuple(sum(1 for x in a if x==i) for i in range(3))
for a in range(3):
    for e in range(3): T[ex(a,a,e)].append((40,None,[(e,e)]))
for a,b,c in product(range(3),repeat=3): T[ex(a,b,c)].append((-1,None,[(a,a),(b,b),(c,c)]))
for d,c in ((0,1),(0,2),(1,2)):
    for e in range(3):
        u=(c,d)
        T[ex(d,d,e)].append((-1,u,[(c,d),(c,d),(e,e)]))
        T[ex(c,c,e)].append((-1,u,[(d,c),(d,c),(e,e)]))
        T[ex(d,c,e)].append((1,u,[(c,d),(d,c),(e,e)])); T[ex(d,c,e)].append((1,u,[(d,c),(c,d),(e,e)]))
fmt=lambda t:f"({t[0]}, {'none' if t[1] is None else 'some '+str(t[1])}, [{', '.join(map(str,t[2]))}])"
if __name__=='__main__':
    o=["/-- Words of the coefficient of `X₀^a X₁^b X₂^c` in `Φ`. -/\ndef phC : ℕ × ℕ × ℕ → List Wd"]
    for m in mons3: o.append(f"  | {m} => ["+", ".join(map(fmt,T[m]))+"]")
    o.append("  | _ => []\ndef mon3 : List (ℕ × ℕ × ℕ) := ["+", ".join(map(str,mons3))+"]")
    o.append('''
/-- **Every coefficient of `Φ`.** -/
theorem phi_words (X : Fin 3 → ℤ) (f : ℕ → ℕ → ℕ → ℤ) {k : ℕ} (hk : k < 7) :
    phiV X (f 0) k = (mon3.map fun m => (X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2) • sem f (swE (phC m)) k).sum := by
  have e : phiV X (f 0) k = (40 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)) • opT (zL X) k (f 0 k) + (-1 : ℤ) • opT (zL X) k (opT (zL X) k (opT (zL X) k (f 0 k))) +
      (-σ 1 0 k) • opT (aL X 0 1) k (opT (aL X 0 1) k (opT (zL X) k (f 0 k))) + (-σ 2 0 k) • opT (aL X 0 2) k (opT (aL X 0 2) k (opT (zL X) k (f 0 k))) +
        (-σ 2 1 k) • opT (aL X 1 2) k (opT (aL X 1 2) k (opT (zL X) k (f 0 k))) := by
    funext j; unfold phiV; rfl
  rw [e]
  unfold mon3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, swE_sem f hk]
  unfold phC zL aL
  simp only [opT_oo hk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wv, cw]
  generalize f 0 k = v
  generalize oo 0 0 k = p; generalize oo 1 1 k = q; generalize oo 2 2 k = r
  generalize oo 1 0 k = a; generalize oo 0 1 k = b; generalize oo 2 0 k = c; generalize oo 0 2 k = d; generalize oo 2 1 k = g; generalize oo 1 2 k = h
  generalize σ 1 0 k = s1; generalize σ 2 0 k = s2; generalize σ 2 1 k = s3
  generalize X 0 = x; generalize X 1 = y; generalize X 2 = z
  simp only [map_add, map_smul, smul_add, smul_smul, add_zero]
  module

/-! ### `H₃` -/
/-- The coefficient arrays: `X_c³`, then `X_c X_d²` with the third colour `e`. -/
def h3C : ℕ × ℕ × ℕ → ℕ → ℕ → ℤ''')
    H={}
    for c in range(3):
        d,e=[x for x in range(3) if x!=c]
        H[ex(c,c,c)]=[(-6,(c,d)),(-6,(c,e))]
        H[ex(c,d,d)]=[(8,(c,d)),(-2,(c,e))]; H[ex(c,e,e)]=[(8,(c,e)),(-2,(c,d))]
    for m in mons3:
        if m in H: o.append(f"  | {m}, k => fun j => "+" + ".join(f"{a} * uV {c} {d} k j" for a,(c,d) in H[m]))
    o.append("  | _, _ => fun _ => 0")
    o.append('''/-- **Every coefficient of `H₃`.** -/
theorem h3_words (X : Fin 3 → ℤ) (k j : ℕ) : h3V X k j = (mon3.map fun m => (X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2) * h3C m k j).sum := by
  have t : ∀ c d : Fin 3, d ≠ c → tz X d c = X c * (10 * X d ^ 2 - 2 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - 4 * X c ^ 2) := fun c d h => ite_eq_right h
  unfold h3V
  rw [t 0 1 (by decide), t 0 2 (by decide), t 1 0 (by decide), t 1 2 (by decide), t 2 0 (by decide), t 2 1 (by decide)]
  unfold mon3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3C]
  ring

#print axioms phi_words
#print axioms h3_words''')
    from pathlib import Path
    s=(Path(__file__).resolve().parents[1]/'lean'/'SourceWords.lean').read_text()
    assert "\n".join(o) in s; print('words equal')
