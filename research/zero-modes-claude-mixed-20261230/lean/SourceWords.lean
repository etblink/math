import LeftSum

/-! LOCAL CANDIDATE, not qualified. The coefficients of the cubic sources, as short lists of ordered words.

`phC` lists, for the ten monomials of degree three, the ordered words in the contractions with their integer coefficients; the units
`σ` depend on the block occupation. **`phi_words`**: `phiV X` is the sum of `X^α` times these arrays, for all integers `X`; the order
is the literal one, the colour square on the left of the field. `h3C`, `h3_words`: the nine coefficient arrays of `H₃`, combinations of
two of the six stored arrays `u_{cd}`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open FCP.DigitArrays
open Finset

/-! ### One contraction as a linear map -/
theorem rowV_add (row : List (ℕ × ℤ)) (x y : ℕ → ℤ) : rowV row (fun q => x q + y q) = rowV row x + rowV row y := by
  unfold rowV; rw [← List.sum_map_add]; exact congrArg List.sum (List.map_congr_left fun e _ => mul_add _ _ _)
theorem rowV_mul (row : List (ℕ × ℤ)) (c : ℤ) (x : ℕ → ℤ) : rowV row (fun q => c * x q) = c * rowV row x := by
  unfold rowV; rw [← List.sum_map_mul_left]; exact congrArg List.sum (List.map_congr_left fun e _ => by ring)
theorem sumV_add (N : ℕ) (L : List (ℕ × Mat)) (v w : ℕ → ℤ) : sumV N L (v + w) = sumV N L v + sumV N L w := by
  funext j; change (L.map fun e => lv e.2 N e.1 (v + w) j).sum = (L.map _).sum + (L.map _).sum
  rw [← List.sum_map_add]; exact congrArg List.sum (List.map_congr_left fun e _ => rowV_add _ _ _)
theorem sumV_mul (N : ℕ) (L : List (ℕ × Mat)) (c : ℤ) (v : ℕ → ℤ) : sumV N L (c • v) = c • sumV N L v := by
  funext j; change (L.map fun e => lv e.2 N e.1 (c • v) j).sum = c * (L.map _).sum
  rw [← List.sum_map_mul_left]; exact congrArg List.sum (List.map_congr_left fun e _ => rowV_mul _ _ _)
/-- The array of one contraction. -/
def oo (a x : Fin 3) (k : ℕ) : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℤ) where
  toFun v := sumV (nn k) (lvs (nn k) (R a.val x.val k)) v
  map_add' := sumV_add _ _
  map_smul' := sumV_mul _ _
theorem opT_oo {k : ℕ} (hk : k < 7) (L : List (ℤ × Fin 3 × Fin 3)) (v : ℕ → ℤ) : opT L k v = (L.map fun e => e.1 • oo e.2.1 e.2.2 k v).sum := by
  funext j; rw [opT_eq hk]
  induction L with
  | nil => rfl
  | cons e L ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; rfl

/-! ### Words -/
/-- A word applied to the seed; the first letter acts last. -/
def wd : List (Fin 3 × Fin 3) → Ex | [] => .b 0 | p :: w => .o [(1, p.1, p.2)] (wd w)
/-- Coefficient `c` times the square of the unit of `K_{a,x}`, if any. -/
def cw (c : ℤ) (u : Option (Fin 3 × Fin 3)) (k : ℕ) : ℤ := match u with | none => c | some p => c * σ p.1 p.2 k
abbrev Wd := ℤ × Option (Fin 3 × Fin 3) × List (Fin 3 × Fin 3)
def swE : List Wd → Ex | [] => .s (fun _ => 0) (.b 0) (fun _ => 0) (.b 0) | [t] => .s (cw t.1 t.2.1) (wd t.2.2) (fun _ => 0) (.b 0) | t :: L => .s (cw t.1 t.2.1) (wd t.2.2) (fun _ => 1) (swE L)
def wv (k : ℕ) (v : ℕ → ℤ) : List (Fin 3 × Fin 3) → ℕ → ℤ | [] => v | p :: w => oo p.1 p.2 k (wv k v w)
theorem wd_sem (f : ℕ → ℕ → ℕ → ℤ) {k : ℕ} (hk : k < 7) : ∀ w, sem f (wd w) k = wv k (f 0 k) w
  | [] => rfl
  | p :: w => by change opT [(1, p.1, p.2)] k (sem f (wd w) k) = _; rw [opT_oo hk, wd_sem f hk w, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, one_smul]; rfl
theorem swE_sem (f : ℕ → ℕ → ℕ → ℤ) {k : ℕ} (hk : k < 7) : ∀ L, sem f (swE L) k = (L.map fun t => cw t.1 t.2.1 k • wv k (f 0 k) t.2.2).sum
  | [] => by funext j; change 0 * _ + 0 * _ = (0 : ℤ); ring
  | [t] => by
    rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, ← wd_sem f hk]
    funext j; change _ * _ + 0 * _ = _ * _; rw [zero_mul, add_zero]
  | t :: t' :: L => by
    rw [List.map_cons, List.sum_cons, ← swE_sem f hk (t' :: L), ← wd_sem f hk]
    funext j; exact congrArg (cw t.1 t.2.1 k * sem f (wd t.2.2) k j + ·) (one_mul (sem f (swE (t' :: L)) k j))

/-- Words of the coefficient of `X₀^a X₁^b X₂^c` in `Φ`. -/
def phC : ℕ × ℕ × ℕ → List Wd
  | (3, 0, 0) => [(40, none, [(0, 0)]), (-1, none, [(0, 0), (0, 0), (0, 0)]), (-1, some (1, 0), [(1, 0), (1, 0), (0, 0)]), (-1, some (2, 0), [(2, 0), (2, 0), (0, 0)])]
  | (2, 1, 0) => [(40, none, [(1, 1)]), (-1, none, [(0, 0), (0, 0), (1, 1)]), (-1, none, [(0, 0), (1, 1), (0, 0)]), (-1, none, [(1, 1), (0, 0), (0, 0)]), (1, some (1, 0), [(1, 0), (0, 1), (0, 0)]), (1, some (1, 0), [(0, 1), (1, 0), (0, 0)]), (-1, some (1, 0), [(1, 0), (1, 0), (1, 1)]), (-1, some (2, 0), [(2, 0), (2, 0), (1, 1)])]
  | (2, 0, 1) => [(40, none, [(2, 2)]), (-1, none, [(0, 0), (0, 0), (2, 2)]), (-1, none, [(0, 0), (2, 2), (0, 0)]), (-1, none, [(2, 2), (0, 0), (0, 0)]), (-1, some (1, 0), [(1, 0), (1, 0), (2, 2)]), (1, some (2, 0), [(2, 0), (0, 2), (0, 0)]), (1, some (2, 0), [(0, 2), (2, 0), (0, 0)]), (-1, some (2, 0), [(2, 0), (2, 0), (2, 2)])]
  | (1, 2, 0) => [(40, none, [(0, 0)]), (-1, none, [(0, 0), (1, 1), (1, 1)]), (-1, none, [(1, 1), (0, 0), (1, 1)]), (-1, none, [(1, 1), (1, 1), (0, 0)]), (-1, some (1, 0), [(0, 1), (0, 1), (0, 0)]), (1, some (1, 0), [(1, 0), (0, 1), (1, 1)]), (1, some (1, 0), [(0, 1), (1, 0), (1, 1)]), (-1, some (2, 1), [(2, 1), (2, 1), (0, 0)])]
  | (1, 1, 1) => [(-1, none, [(0, 0), (1, 1), (2, 2)]), (-1, none, [(0, 0), (2, 2), (1, 1)]), (-1, none, [(1, 1), (0, 0), (2, 2)]), (-1, none, [(1, 1), (2, 2), (0, 0)]), (-1, none, [(2, 2), (0, 0), (1, 1)]), (-1, none, [(2, 2), (1, 1), (0, 0)]), (1, some (1, 0), [(1, 0), (0, 1), (2, 2)]), (1, some (1, 0), [(0, 1), (1, 0), (2, 2)]), (1, some (2, 0), [(2, 0), (0, 2), (1, 1)]), (1, some (2, 0), [(0, 2), (2, 0), (1, 1)]), (1, some (2, 1), [(2, 1), (1, 2), (0, 0)]), (1, some (2, 1), [(1, 2), (2, 1), (0, 0)])]
  | (1, 0, 2) => [(40, none, [(0, 0)]), (-1, none, [(0, 0), (2, 2), (2, 2)]), (-1, none, [(2, 2), (0, 0), (2, 2)]), (-1, none, [(2, 2), (2, 2), (0, 0)]), (-1, some (2, 0), [(0, 2), (0, 2), (0, 0)]), (1, some (2, 0), [(2, 0), (0, 2), (2, 2)]), (1, some (2, 0), [(0, 2), (2, 0), (2, 2)]), (-1, some (2, 1), [(1, 2), (1, 2), (0, 0)])]
  | (0, 3, 0) => [(40, none, [(1, 1)]), (-1, none, [(1, 1), (1, 1), (1, 1)]), (-1, some (1, 0), [(0, 1), (0, 1), (1, 1)]), (-1, some (2, 1), [(2, 1), (2, 1), (1, 1)])]
  | (0, 2, 1) => [(40, none, [(2, 2)]), (-1, none, [(1, 1), (1, 1), (2, 2)]), (-1, none, [(1, 1), (2, 2), (1, 1)]), (-1, none, [(2, 2), (1, 1), (1, 1)]), (-1, some (1, 0), [(0, 1), (0, 1), (2, 2)]), (1, some (2, 1), [(2, 1), (1, 2), (1, 1)]), (1, some (2, 1), [(1, 2), (2, 1), (1, 1)]), (-1, some (2, 1), [(2, 1), (2, 1), (2, 2)])]
  | (0, 1, 2) => [(40, none, [(1, 1)]), (-1, none, [(1, 1), (2, 2), (2, 2)]), (-1, none, [(2, 2), (1, 1), (2, 2)]), (-1, none, [(2, 2), (2, 2), (1, 1)]), (-1, some (2, 0), [(0, 2), (0, 2), (1, 1)]), (-1, some (2, 1), [(1, 2), (1, 2), (1, 1)]), (1, some (2, 1), [(2, 1), (1, 2), (2, 2)]), (1, some (2, 1), [(1, 2), (2, 1), (2, 2)])]
  | (0, 0, 3) => [(40, none, [(2, 2)]), (-1, none, [(2, 2), (2, 2), (2, 2)]), (-1, some (2, 0), [(0, 2), (0, 2), (2, 2)]), (-1, some (2, 1), [(1, 2), (1, 2), (2, 2)])]
  | _ => []
def mon3 : List (ℕ × ℕ × ℕ) := [(3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]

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
def h3C : ℕ × ℕ × ℕ → ℕ → ℕ → ℤ
  | (3, 0, 0), k => fun j => -6 * uV 0 1 k j + -6 * uV 0 2 k j
  | (2, 1, 0), k => fun j => 8 * uV 1 0 k j + -2 * uV 1 2 k j
  | (2, 0, 1), k => fun j => 8 * uV 2 0 k j + -2 * uV 2 1 k j
  | (1, 2, 0), k => fun j => 8 * uV 0 1 k j + -2 * uV 0 2 k j
  | (1, 0, 2), k => fun j => 8 * uV 0 2 k j + -2 * uV 0 1 k j
  | (0, 3, 0), k => fun j => -6 * uV 1 0 k j + -6 * uV 1 2 k j
  | (0, 2, 1), k => fun j => 8 * uV 2 1 k j + -2 * uV 2 0 k j
  | (0, 1, 2), k => fun j => 8 * uV 1 2 k j + -2 * uV 1 0 k j
  | (0, 0, 3), k => fun j => -6 * uV 2 0 k j + -6 * uV 2 1 k j
  | _, _ => fun _ => 0
/-- **Every coefficient of `H₃`.** -/
theorem h3_words (X : Fin 3 → ℤ) (k j : ℕ) : h3V X k j = (mon3.map fun m => (X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2) * h3C m k j).sum := by
  have t : ∀ c d : Fin 3, d ≠ c → tz X d c = X c * (10 * X d ^ 2 - 2 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - 4 * X c ^ 2) := fun c d h => ite_eq_right h
  unfold h3V
  rw [t 0 1 (by decide), t 0 2 (by decide), t 1 0 (by decide), t 1 2 (by decide), t 2 0 (by decide), t 2 1 (by decide)]
  unfold mon3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3C]
  ring

#print axioms phi_words
#print axioms h3_words
end
end FCP.BlockArrays
