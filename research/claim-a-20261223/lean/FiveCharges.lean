import HeavyRaise
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

/-! LOCAL CANDIDATE, not qualified. A product of five charges with highest weight `N = 3`.

Axes `(o,i) = (0,7)`, `(a,b) = (1,3)`, `(a',b') = (2,5)`. For the original gamma matrices the charges `Q_{2j} ± i Q_{2j+1}` are weight vectors. Five of them are closed
under the raising operators that contain the first plane, and `J_13 + J_25` has the value 3 on their product. So the product, applied to a vector `v` with `J v = 0`,
satisfies the highest-weight equations with `N = 3`. Algebra only: `V` is any module. Whether the product is zero is not decided here. -/
set_option autoImplicit false

namespace FCP.FiveCharges
noncomputable section
open FCP.HeavyRaise

/-- Column of the nonzero entry in each row of the nine gamma matrices, and its sign. -/
def col : Fin 9 → Fin 16 → Fin 16 := ![
    ![9, 8, 11, 10, 13, 12, 15, 14, 1, 0, 3, 2, 5, 4, 7, 6],
    ![11, 10, 9, 8, 15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4],
    ![14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1],
    ![10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5],
    ![12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3],
    ![15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    ![13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2],
    ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]
def sgn : Fin 9 → Fin 16 → ℤ := ![
    ![1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1],
    ![1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1],
    ![1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1],
    ![1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1],
    ![1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1],
    ![1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1]]

open private gammaInt in FCP.BFSSGamma9.gamma

set_option maxRecDepth 20000 in
theorem gamma_entry (k : Fin 9) (α β : Fin 16) : FCP.BFSSGamma9.gamma k α β = if col k α = β then (sgn k α : ℝ) else 0 := by
  have h : FCP.BFSSGamma9.gamma k α β = ((if col k α = β then sgn k α else 0 : ℤ) : ℝ) := by
    have e : ∀ (k : Fin 9) (α β : Fin 16), gammaInt k α β = if col k α = β then sgn k α else 0 := by
      change ∀ (k : Fin 9) (α β : Fin 16), (if _ = β then _ else (0 : ℤ)) = if col k α = β then sgn k α else 0
      decide
    exact congrArg (Int.castRingHom ℝ) (e k α β)
  rw [h]; split_ifs <;> simp

theorem product_entry (j k : Fin 9) (α β : Fin 16) :
    (FCP.BFSSGamma9.gamma j * FCP.BFSSGamma9.gamma k) α β = if col k (col j α) = β then ((sgn j α * sgn k (col j α) : ℤ) : ℝ) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (col j α)]
  · rw [gamma_entry, gamma_entry, ite_eq_left rfl]; split_ifs <;> simp
  · intro c _ hc; rw [gamma_entry, ite_eq_right (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `[J_jk, Q_α] = (i/2) Σ_β (γ^jγ^k)_{αβ} Q_β`, evaluated on vectors. -/
def Covariant (J : Fin 9 → Fin 9 → Module.End ℂ V) (Q : Fin 16 → Module.End ℂ V) : Prop := ∀ j k, j ≠ k → ∀ α v,
  J j k (Q α v) = Q α (J j k v) + (Complex.I / 2) • ∑ β, (((FCP.BFSSGamma9.gamma j * FCP.BFSSGamma9.gamma k) α β : ℝ) : ℂ) • Q β v

theorem covariant_row {J : Fin 9 → Fin 9 → Module.End ℂ V} {Q : Fin 16 → Module.End ℂ V} (h : Covariant J Q) {j k : Fin 9} (hjk : j ≠ k) (α : Fin 16) (v : V) :
    J j k (Q α v) = Q α (J j k v) + (Complex.I / 2 * ((sgn j α * sgn k (col j α) : ℤ) : ℂ)) • Q (col k (col j α)) v := by
  rw [h j k hjk, Finset.sum_eq_single (col k (col j α)), product_entry, ite_eq_left rfl, smul_smul]
  · push_cast; rfl
  · intro β _ hβ; rw [product_entry, ite_eq_right (Ne.symm hβ), Complex.ofReal_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The five charges. -/
def D (Q : Fin 16 → Module.End ℂ V) : Fin 5 → Module.End ℂ V :=
  ![Q 10 - Complex.I • Q 11, Q 6 + Complex.I • Q 7, Q 0 + Complex.I • Q 1, Q 4 + Complex.I • Q 5, Q 2 - Complex.I • Q 3]

/-- The product. -/
def five (Q : Fin 16 → Module.End ℂ V) (v : V) : V := D Q 0 (D Q 1 (D Q 2 (D Q 3 (D Q 4 v))))

theorem derivation (T : Module.End ℂ V) (E : Fin 5 → Module.End ℂ V) (c : Fin 5 → ℂ) (h : ∀ m v, T (E m v) = E m (T v) + c m • E m v) {v : V} (hv : T v = 0) :
    T (E 0 (E 1 (E 2 (E 3 (E 4 v))))) = (c 0 + c 1 + c 2 + c 3 + c 4) • E 0 (E 1 (E 2 (E 3 (E 4 v)))) := by
  simp only [h, hv, map_zero, zero_add, map_add, map_smul]; module

theorem raising (T : Module.End ℂ V) (E : Fin 5 → Module.End ℂ V) (h : ∀ m, m ≠ 4 → ∀ v, T (E m v) = E m (T v)) (c : ℂ) (n : Fin 5)
    (h4 : ∀ v, T (E 4 v) = E 4 (T v) + c • E n v) {v : V} (hv : T v = 0) (h0 : E 0 (E 1 (E 2 (E 3 (E n v)))) = 0) : T (E 0 (E 1 (E 2 (E 3 (E 4 v))))) = 0 := by
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h4, hv, map_zero, zero_add]
  simp only [map_smul, h0, smul_zero]

/-- One row, with the partner and the sign read off. -/
theorem row {J : Fin 9 → Fin 9 → Module.End ℂ V} {Q : Fin 16 → Module.End ℂ V} (h : Covariant J Q) {j k : Fin 9} (hjk : j ≠ k) {α β : Fin 16} {s : ℤ}
    (hβ : col k (col j α) = β) (hs : sgn j α * sgn k (col j α) = s) (v : V) : J j k (Q α v) = Q α (J j k v) + (Complex.I / 2 * (s : ℂ)) • Q β v := by
  rw [covariant_row h hjk, hβ, hs]

/-- Closes polynomial identities in `i` of degree at most three. -/
local macro "scal" : tactic => `(tactic| first
  | ring1
  | (push_cast; ring1)
  | (simp; ring1)
  | (push_cast; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring1)
  | (push_cast; ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; done)
  | (push_cast; ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; ring1)
  | (simp; ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; done)
  | fail "scalar identity")

section Weights
variable {J : Fin 9 → Fin 9 → Module.End ℂ V} {Q : Fin 16 → Module.End ℂ V} (h : Covariant J Q)
include h

set_option linter.unusedSimpArgs false in
/-- First weight. -/
theorem weight_first (m : Fin 5) (v : V) : (J 0 7) (D Q m v) = D Q m ((J 0 7) v) + (![1 / 2, 1 / 2, 1 / 2, 1 / 2, -1 / 2] : Fin 5 → ℂ) m • D Q m v := by
  fin_cases m
  · change (J 0 7) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 7) v) + (1 / 2 : ℂ) • (Q 10 - Complex.I • Q 11) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 10) = 11 by decide) (show sgn 0 10 * sgn 7 (col 0 10) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 11) = 10 by decide) (show sgn 0 11 * sgn 7 (col 0 11) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 7) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 7) v) + (1 / 2 : ℂ) • (Q 6 + Complex.I • Q 7) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 6) = 7 by decide) (show sgn 0 6 * sgn 7 (col 0 6) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 7) = 6 by decide) (show sgn 0 7 * sgn 7 (col 0 7) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 7) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 7) v) + (1 / 2 : ℂ) • (Q 0 + Complex.I • Q 1) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 0) = 1 by decide) (show sgn 0 0 * sgn 7 (col 0 0) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 1) = 0 by decide) (show sgn 0 1 * sgn 7 (col 0 1) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 7) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 7) v) + (1 / 2 : ℂ) • (Q 4 + Complex.I • Q 5) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 4) = 5 by decide) (show sgn 0 4 * sgn 7 (col 0 4) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 5) = 4 by decide) (show sgn 0 5 * sgn 7 (col 0 5) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 7) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 7) v) + (-1 / 2 : ℂ) • (Q 2 - Complex.I • Q 3) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 2) = 3 by decide) (show sgn 0 2 * sgn 7 (col 0 2) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 7 by decide) (show col 7 (col 0 3) = 2 by decide) (show sgn 0 3 * sgn 7 (col 0 3) = -1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Sum of the second and third weight. -/
theorem weight_sum (m : Fin 5) (v : V) : (J 1 3 + J 2 5) (D Q m v) = D Q m ((J 1 3 + J 2 5) v) + (![1, 1, 0, 0, 1] : Fin 5 → ℂ) m • D Q m v := by
  fin_cases m
  · change (J 1 3 + J 2 5) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 1 3 + J 2 5) v) + (1 : ℂ) • (Q 10 - Complex.I • Q 11) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 10) = 11 by decide) (show sgn 1 10 * sgn 3 (col 1 10) = -1 by decide),
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 11) = 10 by decide) (show sgn 1 11 * sgn 3 (col 1 11) = 1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 10) = 11 by decide) (show sgn 2 10 * sgn 5 (col 2 10) = -1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 11) = 10 by decide) (show sgn 2 11 * sgn 5 (col 2 11) = 1 by decide)]
    match_scalars <;> scal
  · change (J 1 3 + J 2 5) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 1 3 + J 2 5) v) + (1 : ℂ) • (Q 6 + Complex.I • Q 7) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 6) = 7 by decide) (show sgn 1 6 * sgn 3 (col 1 6) = 1 by decide),
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 7) = 6 by decide) (show sgn 1 7 * sgn 3 (col 1 7) = -1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 6) = 7 by decide) (show sgn 2 6 * sgn 5 (col 2 6) = 1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 7) = 6 by decide) (show sgn 2 7 * sgn 5 (col 2 7) = -1 by decide)]
    match_scalars <;> scal
  · change (J 1 3 + J 2 5) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 1 3 + J 2 5) v) + (0 : ℂ) • (Q 0 + Complex.I • Q 1) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 0) = 1 by decide) (show sgn 1 0 * sgn 3 (col 1 0) = -1 by decide),
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 1) = 0 by decide) (show sgn 1 1 * sgn 3 (col 1 1) = 1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 0) = 1 by decide) (show sgn 2 0 * sgn 5 (col 2 0) = 1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 1) = 0 by decide) (show sgn 2 1 * sgn 5 (col 2 1) = -1 by decide)]
    match_scalars <;> scal
  · change (J 1 3 + J 2 5) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 1 3 + J 2 5) v) + (0 : ℂ) • (Q 4 + Complex.I • Q 5) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 4) = 5 by decide) (show sgn 1 4 * sgn 3 (col 1 4) = 1 by decide),
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 5) = 4 by decide) (show sgn 1 5 * sgn 3 (col 1 5) = -1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 4) = 5 by decide) (show sgn 2 4 * sgn 5 (col 2 4) = -1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 5) = 4 by decide) (show sgn 2 5 * sgn 5 (col 2 5) = 1 by decide)]
    match_scalars <;> scal
  · change (J 1 3 + J 2 5) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 1 3 + J 2 5) v) + (1 : ℂ) • (Q 2 - Complex.I • Q 3) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 2) = 3 by decide) (show sgn 1 2 * sgn 3 (col 1 2) = -1 by decide),
      row h (show (1 : Fin 9) ≠ 3 by decide) (show col 3 (col 1 3) = 2 by decide) (show sgn 1 3 * sgn 3 (col 1 3) = 1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 2) = 3 by decide) (show sgn 2 2 * sgn 5 (col 2 2) = -1 by decide),
      row h (show (2 : Fin 9) ≠ 5 by decide) (show col 5 (col 2 3) = 2 by decide) (show sgn 2 3 * sgn 5 (col 2 3) = 1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Raising with axis 1. -/
theorem raise_1 (m : Fin 5) (v : V) : (J 0 1 + Complex.I • J 7 1) (D Q m v) = D Q m ((J 0 1 + Complex.I • J 7 1) v) + (if m = 4 then (Complex.I : ℂ) • D Q 2 v else 0) := by
  fin_cases m
  · change (J 0 1 + Complex.I • J 7 1) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 1 + Complex.I • J 7 1) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 10) = 8 by decide) (show sgn 0 10 * sgn 1 (col 0 10) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 11) = 9 by decide) (show sgn 0 11 * sgn 1 (col 0 11) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 10) = 9 by decide) (show sgn 7 10 * sgn 1 (col 7 10) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 11) = 8 by decide) (show sgn 7 11 * sgn 1 (col 7 11) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 1 + Complex.I • J 7 1) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 1 + Complex.I • J 7 1) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 6) = 4 by decide) (show sgn 0 6 * sgn 1 (col 0 6) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 7) = 5 by decide) (show sgn 0 7 * sgn 1 (col 0 7) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 6) = 5 by decide) (show sgn 7 6 * sgn 1 (col 7 6) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 7) = 4 by decide) (show sgn 7 7 * sgn 1 (col 7 7) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 1 + Complex.I • J 7 1) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 1 + Complex.I • J 7 1) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 0) = 2 by decide) (show sgn 0 0 * sgn 1 (col 0 0) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 1) = 3 by decide) (show sgn 0 1 * sgn 1 (col 0 1) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 0) = 3 by decide) (show sgn 7 0 * sgn 1 (col 7 0) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 1) = 2 by decide) (show sgn 7 1 * sgn 1 (col 7 1) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 1 + Complex.I • J 7 1) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 1 + Complex.I • J 7 1) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 4) = 6 by decide) (show sgn 0 4 * sgn 1 (col 0 4) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 5) = 7 by decide) (show sgn 0 5 * sgn 1 (col 0 5) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 4) = 7 by decide) (show sgn 7 4 * sgn 1 (col 7 4) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 5) = 6 by decide) (show sgn 7 5 * sgn 1 (col 7 5) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 1 + Complex.I • J 7 1) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 1 + Complex.I • J 7 1) v) + (Complex.I : ℂ) • (Q 0 + Complex.I • Q 1) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 2) = 0 by decide) (show sgn 0 2 * sgn 1 (col 0 2) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 1 by decide) (show col 1 (col 0 3) = 1 by decide) (show sgn 0 3 * sgn 1 (col 0 3) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 2) = 1 by decide) (show sgn 7 2 * sgn 1 (col 7 2) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 1 by decide) (show col 1 (col 7 3) = 0 by decide) (show sgn 7 3 * sgn 1 (col 7 3) = 1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Raising with axis 2. -/
theorem raise_2 (m : Fin 5) (v : V) : (J 0 2 + Complex.I • J 7 2) (D Q m v) = D Q m ((J 0 2 + Complex.I • J 7 2) v) + (if m = 4 then (-1 : ℂ) • D Q 3 v else 0) := by
  fin_cases m
  · change (J 0 2 + Complex.I • J 7 2) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 2 + Complex.I • J 7 2) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 10) = 13 by decide) (show sgn 0 10 * sgn 2 (col 0 10) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 11) = 12 by decide) (show sgn 0 11 * sgn 2 (col 0 11) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 10) = 12 by decide) (show sgn 7 10 * sgn 2 (col 7 10) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 11) = 13 by decide) (show sgn 7 11 * sgn 2 (col 7 11) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 2 + Complex.I • J 7 2) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 2 + Complex.I • J 7 2) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 6) = 1 by decide) (show sgn 0 6 * sgn 2 (col 0 6) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 7) = 0 by decide) (show sgn 0 7 * sgn 2 (col 0 7) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 6) = 0 by decide) (show sgn 7 6 * sgn 2 (col 7 6) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 7) = 1 by decide) (show sgn 7 7 * sgn 2 (col 7 7) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 2 + Complex.I • J 7 2) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 2 + Complex.I • J 7 2) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 0) = 7 by decide) (show sgn 0 0 * sgn 2 (col 0 0) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 1) = 6 by decide) (show sgn 0 1 * sgn 2 (col 0 1) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 0) = 6 by decide) (show sgn 7 0 * sgn 2 (col 7 0) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 1) = 7 by decide) (show sgn 7 1 * sgn 2 (col 7 1) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 2 + Complex.I • J 7 2) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 2 + Complex.I • J 7 2) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 4) = 3 by decide) (show sgn 0 4 * sgn 2 (col 0 4) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 5) = 2 by decide) (show sgn 0 5 * sgn 2 (col 0 5) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 4) = 2 by decide) (show sgn 7 4 * sgn 2 (col 7 4) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 5) = 3 by decide) (show sgn 7 5 * sgn 2 (col 7 5) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 2 + Complex.I • J 7 2) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 2 + Complex.I • J 7 2) v) + (-1 : ℂ) • (Q 4 + Complex.I • Q 5) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 2) = 5 by decide) (show sgn 0 2 * sgn 2 (col 0 2) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 2 by decide) (show col 2 (col 0 3) = 4 by decide) (show sgn 0 3 * sgn 2 (col 0 3) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 2) = 4 by decide) (show sgn 7 2 * sgn 2 (col 7 2) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 2 by decide) (show col 2 (col 7 3) = 5 by decide) (show sgn 7 3 * sgn 2 (col 7 3) = -1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Raising with axis 3. -/
theorem raise_3 (m : Fin 5) (v : V) : (J 0 3 + Complex.I • J 7 3) (D Q m v) = D Q m ((J 0 3 + Complex.I • J 7 3) v) + (if m = 4 then (-1 : ℂ) • D Q 2 v else 0) := by
  fin_cases m
  · change (J 0 3 + Complex.I • J 7 3) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 3 + Complex.I • J 7 3) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 10) = 9 by decide) (show sgn 0 10 * sgn 3 (col 0 10) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 11) = 8 by decide) (show sgn 0 11 * sgn 3 (col 0 11) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 10) = 8 by decide) (show sgn 7 10 * sgn 3 (col 7 10) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 11) = 9 by decide) (show sgn 7 11 * sgn 3 (col 7 11) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 3 + Complex.I • J 7 3) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 3 + Complex.I • J 7 3) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 6) = 5 by decide) (show sgn 0 6 * sgn 3 (col 0 6) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 7) = 4 by decide) (show sgn 0 7 * sgn 3 (col 0 7) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 6) = 4 by decide) (show sgn 7 6 * sgn 3 (col 7 6) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 7) = 5 by decide) (show sgn 7 7 * sgn 3 (col 7 7) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 3 + Complex.I • J 7 3) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 3 + Complex.I • J 7 3) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 0) = 3 by decide) (show sgn 0 0 * sgn 3 (col 0 0) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 1) = 2 by decide) (show sgn 0 1 * sgn 3 (col 0 1) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 0) = 2 by decide) (show sgn 7 0 * sgn 3 (col 7 0) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 1) = 3 by decide) (show sgn 7 1 * sgn 3 (col 7 1) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 3 + Complex.I • J 7 3) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 3 + Complex.I • J 7 3) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 4) = 7 by decide) (show sgn 0 4 * sgn 3 (col 0 4) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 5) = 6 by decide) (show sgn 0 5 * sgn 3 (col 0 5) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 4) = 6 by decide) (show sgn 7 4 * sgn 3 (col 7 4) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 5) = 7 by decide) (show sgn 7 5 * sgn 3 (col 7 5) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 3 + Complex.I • J 7 3) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 3 + Complex.I • J 7 3) v) + (-1 : ℂ) • (Q 0 + Complex.I • Q 1) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 2) = 1 by decide) (show sgn 0 2 * sgn 3 (col 0 2) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 3 by decide) (show col 3 (col 0 3) = 0 by decide) (show sgn 0 3 * sgn 3 (col 0 3) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 2) = 0 by decide) (show sgn 7 2 * sgn 3 (col 7 2) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 3 by decide) (show col 3 (col 7 3) = 1 by decide) (show sgn 7 3 * sgn 3 (col 7 3) = -1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Raising with axis 4. -/
theorem raise_4 (m : Fin 5) (v : V) : (J 0 4 + Complex.I • J 7 4) (D Q m v) = D Q m ((J 0 4 + Complex.I • J 7 4) v) + (if m = 4 then (1 : ℂ) • D Q 1 v else 0) := by
  fin_cases m
  · change (J 0 4 + Complex.I • J 7 4) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 4 + Complex.I • J 7 4) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 10) = 15 by decide) (show sgn 0 10 * sgn 4 (col 0 10) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 11) = 14 by decide) (show sgn 0 11 * sgn 4 (col 0 11) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 10) = 14 by decide) (show sgn 7 10 * sgn 4 (col 7 10) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 11) = 15 by decide) (show sgn 7 11 * sgn 4 (col 7 11) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 4 + Complex.I • J 7 4) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 4 + Complex.I • J 7 4) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 6) = 3 by decide) (show sgn 0 6 * sgn 4 (col 0 6) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 7) = 2 by decide) (show sgn 0 7 * sgn 4 (col 0 7) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 6) = 2 by decide) (show sgn 7 6 * sgn 4 (col 7 6) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 7) = 3 by decide) (show sgn 7 7 * sgn 4 (col 7 7) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 4 + Complex.I • J 7 4) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 4 + Complex.I • J 7 4) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 0) = 5 by decide) (show sgn 0 0 * sgn 4 (col 0 0) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 1) = 4 by decide) (show sgn 0 1 * sgn 4 (col 0 1) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 0) = 4 by decide) (show sgn 7 0 * sgn 4 (col 7 0) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 1) = 5 by decide) (show sgn 7 1 * sgn 4 (col 7 1) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 4 + Complex.I • J 7 4) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 4 + Complex.I • J 7 4) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 4) = 1 by decide) (show sgn 0 4 * sgn 4 (col 0 4) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 5) = 0 by decide) (show sgn 0 5 * sgn 4 (col 0 5) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 4) = 0 by decide) (show sgn 7 4 * sgn 4 (col 7 4) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 5) = 1 by decide) (show sgn 7 5 * sgn 4 (col 7 5) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 4 + Complex.I • J 7 4) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 4 + Complex.I • J 7 4) v) + (1 : ℂ) • (Q 6 + Complex.I • Q 7) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 2) = 7 by decide) (show sgn 0 2 * sgn 4 (col 0 2) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 4 by decide) (show col 4 (col 0 3) = 6 by decide) (show sgn 0 3 * sgn 4 (col 0 3) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 2) = 6 by decide) (show sgn 7 2 * sgn 4 (col 7 2) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 4 by decide) (show col 4 (col 7 3) = 7 by decide) (show sgn 7 3 * sgn 4 (col 7 3) = 1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Raising with axis 5. -/
theorem raise_5 (m : Fin 5) (v : V) : (J 0 5 + Complex.I • J 7 5) (D Q m v) = D Q m ((J 0 5 + Complex.I • J 7 5) v) + (if m = 4 then (-Complex.I : ℂ) • D Q 3 v else 0) := by
  fin_cases m
  · change (J 0 5 + Complex.I • J 7 5) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 5 + Complex.I • J 7 5) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 10) = 12 by decide) (show sgn 0 10 * sgn 5 (col 0 10) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 11) = 13 by decide) (show sgn 0 11 * sgn 5 (col 0 11) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 10) = 13 by decide) (show sgn 7 10 * sgn 5 (col 7 10) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 11) = 12 by decide) (show sgn 7 11 * sgn 5 (col 7 11) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 5 + Complex.I • J 7 5) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 5 + Complex.I • J 7 5) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 6) = 0 by decide) (show sgn 0 6 * sgn 5 (col 0 6) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 7) = 1 by decide) (show sgn 0 7 * sgn 5 (col 0 7) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 6) = 1 by decide) (show sgn 7 6 * sgn 5 (col 7 6) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 7) = 0 by decide) (show sgn 7 7 * sgn 5 (col 7 7) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 5 + Complex.I • J 7 5) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 5 + Complex.I • J 7 5) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 0) = 6 by decide) (show sgn 0 0 * sgn 5 (col 0 0) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 1) = 7 by decide) (show sgn 0 1 * sgn 5 (col 0 1) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 0) = 7 by decide) (show sgn 7 0 * sgn 5 (col 7 0) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 1) = 6 by decide) (show sgn 7 1 * sgn 5 (col 7 1) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 5 + Complex.I • J 7 5) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 5 + Complex.I • J 7 5) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 4) = 2 by decide) (show sgn 0 4 * sgn 5 (col 0 4) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 5) = 3 by decide) (show sgn 0 5 * sgn 5 (col 0 5) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 4) = 3 by decide) (show sgn 7 4 * sgn 5 (col 7 4) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 5) = 2 by decide) (show sgn 7 5 * sgn 5 (col 7 5) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 5 + Complex.I • J 7 5) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 5 + Complex.I • J 7 5) v) + (-Complex.I : ℂ) • (Q 4 + Complex.I • Q 5) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 2) = 4 by decide) (show sgn 0 2 * sgn 5 (col 0 2) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 5 by decide) (show col 5 (col 0 3) = 5 by decide) (show sgn 0 3 * sgn 5 (col 0 3) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 2) = 5 by decide) (show sgn 7 2 * sgn 5 (col 7 2) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 5 by decide) (show col 5 (col 7 3) = 4 by decide) (show sgn 7 3 * sgn 5 (col 7 3) = -1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Raising with axis 6. -/
theorem raise_6 (m : Fin 5) (v : V) : (J 0 6 + Complex.I • J 7 6) (D Q m v) = D Q m ((J 0 6 + Complex.I • J 7 6) v) + (if m = 4 then (Complex.I : ℂ) • D Q 1 v else 0) := by
  fin_cases m
  · change (J 0 6 + Complex.I • J 7 6) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 6 + Complex.I • J 7 6) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 10) = 14 by decide) (show sgn 0 10 * sgn 6 (col 0 10) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 11) = 15 by decide) (show sgn 0 11 * sgn 6 (col 0 11) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 10) = 15 by decide) (show sgn 7 10 * sgn 6 (col 7 10) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 11) = 14 by decide) (show sgn 7 11 * sgn 6 (col 7 11) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 6 + Complex.I • J 7 6) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 6 + Complex.I • J 7 6) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 6) = 2 by decide) (show sgn 0 6 * sgn 6 (col 0 6) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 7) = 3 by decide) (show sgn 0 7 * sgn 6 (col 0 7) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 6) = 3 by decide) (show sgn 7 6 * sgn 6 (col 7 6) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 7) = 2 by decide) (show sgn 7 7 * sgn 6 (col 7 7) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 6 + Complex.I • J 7 6) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 6 + Complex.I • J 7 6) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 0) = 4 by decide) (show sgn 0 0 * sgn 6 (col 0 0) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 1) = 5 by decide) (show sgn 0 1 * sgn 6 (col 0 1) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 0) = 5 by decide) (show sgn 7 0 * sgn 6 (col 7 0) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 1) = 4 by decide) (show sgn 7 1 * sgn 6 (col 7 1) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 6 + Complex.I • J 7 6) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 6 + Complex.I • J 7 6) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 4) = 0 by decide) (show sgn 0 4 * sgn 6 (col 0 4) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 5) = 1 by decide) (show sgn 0 5 * sgn 6 (col 0 5) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 4) = 1 by decide) (show sgn 7 4 * sgn 6 (col 7 4) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 5) = 0 by decide) (show sgn 7 5 * sgn 6 (col 7 5) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 6 + Complex.I • J 7 6) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 6 + Complex.I • J 7 6) v) + (Complex.I : ℂ) • (Q 6 + Complex.I • Q 7) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 2) = 6 by decide) (show sgn 0 2 * sgn 6 (col 0 2) = 1 by decide),
      row h (show (0 : Fin 9) ≠ 6 by decide) (show col 6 (col 0 3) = 7 by decide) (show sgn 0 3 * sgn 6 (col 0 3) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 2) = 7 by decide) (show sgn 7 2 * sgn 6 (col 7 2) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 6 by decide) (show col 6 (col 7 3) = 6 by decide) (show sgn 7 3 * sgn 6 (col 7 3) = 1 by decide)]
    match_scalars <;> scal

set_option linter.unusedSimpArgs false in
/-- Raising with axis 8. -/
theorem raise_8 (m : Fin 5) (v : V) : (J 0 8 + Complex.I • J 7 8) (D Q m v) = D Q m ((J 0 8 + Complex.I • J 7 8) v) + (if m = 4 then (1 : ℂ) • D Q 0 v else 0) := by
  fin_cases m
  · change (J 0 8 + Complex.I • J 7 8) ((Q 10 - Complex.I • Q 11) v) = (Q 10 - Complex.I • Q 11) ((J 0 8 + Complex.I • J 7 8) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 10) = 3 by decide) (show sgn 0 10 * sgn 8 (col 0 10) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 11) = 2 by decide) (show sgn 0 11 * sgn 8 (col 0 11) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 10) = 2 by decide) (show sgn 7 10 * sgn 8 (col 7 10) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 11) = 3 by decide) (show sgn 7 11 * sgn 8 (col 7 11) = 1 by decide)]
    match_scalars <;> scal
  · change (J 0 8 + Complex.I • J 7 8) ((Q 6 + Complex.I • Q 7) v) = (Q 6 + Complex.I • Q 7) ((J 0 8 + Complex.I • J 7 8) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 6) = 15 by decide) (show sgn 0 6 * sgn 8 (col 0 6) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 7) = 14 by decide) (show sgn 0 7 * sgn 8 (col 0 7) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 6) = 14 by decide) (show sgn 7 6 * sgn 8 (col 7 6) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 7) = 15 by decide) (show sgn 7 7 * sgn 8 (col 7 7) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 8 + Complex.I • J 7 8) ((Q 0 + Complex.I • Q 1) v) = (Q 0 + Complex.I • Q 1) ((J 0 8 + Complex.I • J 7 8) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 0) = 9 by decide) (show sgn 0 0 * sgn 8 (col 0 0) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 1) = 8 by decide) (show sgn 0 1 * sgn 8 (col 0 1) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 0) = 8 by decide) (show sgn 7 0 * sgn 8 (col 7 0) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 1) = 9 by decide) (show sgn 7 1 * sgn 8 (col 7 1) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 8 + Complex.I • J 7 8) ((Q 4 + Complex.I • Q 5) v) = (Q 4 + Complex.I • Q 5) ((J 0 8 + Complex.I • J 7 8) v) + 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 4) = 13 by decide) (show sgn 0 4 * sgn 8 (col 0 4) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 5) = 12 by decide) (show sgn 0 5 * sgn 8 (col 0 5) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 4) = 12 by decide) (show sgn 7 4 * sgn 8 (col 7 4) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 5) = 13 by decide) (show sgn 7 5 * sgn 8 (col 7 5) = -1 by decide)]
    match_scalars <;> scal
  · change (J 0 8 + Complex.I • J 7 8) ((Q 2 - Complex.I • Q 3) v) = (Q 2 - Complex.I • Q 3) ((J 0 8 + Complex.I • J 7 8) v) + (1 : ℂ) • (Q 10 - Complex.I • Q 11) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 2) = 11 by decide) (show sgn 0 2 * sgn 8 (col 0 2) = -1 by decide),
      row h (show (0 : Fin 9) ≠ 8 by decide) (show col 8 (col 0 3) = 10 by decide) (show sgn 0 3 * sgn 8 (col 0 3) = 1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 2) = 10 by decide) (show sgn 7 2 * sgn 8 (col 7 2) = -1 by decide),
      row h (show (7 : Fin 9) ≠ 8 by decide) (show col 8 (col 7 3) = 11 by decide) (show sgn 7 3 * sgn 8 (col 7 3) = -1 by decide)]
    match_scalars <;> scal

/-- **The product of five charges is a highest-weight vector with `N = 3`**, if it is not zero. -/
theorem five_eqs {v : V} (hv : ∀ j k, J j k v = 0) (hn : ∀ m : Fin 5, m ≠ 4 → D Q 0 (D Q 1 (D Q 2 (D Q 3 (D Q m v)))) = 0) :
    Eqs J 0 7 1 3 2 5 (3 / 2) 3 (five Q v) := by
  have up : ∀ k : Fin 9, k ≠ 0 → k ≠ 7 → (J 0 k + Complex.I • J 7 k) (five Q v) = 0 := fun k h0 h7 => by
    have hT : (J 0 k + Complex.I • J 7 k) v = 0 := by rw [LinearMap.add_apply, LinearMap.smul_apply, hv, hv, smul_zero, add_zero]
    have fin : ∀ (c : ℂ) (n : Fin 5), n ≠ 4 → (∀ m v, (J 0 k + Complex.I • J 7 k) (D Q m v) = D Q m ((J 0 k + Complex.I • J 7 k) v) +
        (if m = 4 then c • D Q n v else 0)) → (J 0 k + Complex.I • J 7 k) (five Q v) = 0 := fun c n hn4 h1 =>
      raising _ (D Q) (fun m hm v => by rw [h1, ite_eq_right hm, add_zero]) c n (fun v => by rw [h1, ite_eq_left rfl]) hT (hn n hn4)
    fin_cases k
    · exact absurd rfl h0
    · exact fin _ _ (by decide) (raise_1 h)
    · exact fin _ _ (by decide) (raise_2 h)
    · exact fin _ _ (by decide) (raise_3 h)
    · exact fin _ _ (by decide) (raise_4 h)
    · exact fin _ _ (by decide) (raise_5 h)
    · exact fin _ _ (by decide) (raise_6 h)
    · exact absurd rfl h7
    · exact fin _ _ (by decide) (raise_8 h)
  refine ⟨?_, fun k h0 h7 => ?_, ?_⟩
  · have h1 := derivation (J 0 7) (D Q) _ (weight_first h) (hv 0 7)
    refine h1.trans ?_
    congr 1
    simp; norm_num
  · have h1 := up k h0 h7
    rw [LinearMap.add_apply, LinearMap.smul_apply] at h1
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
  · have h1 := derivation (J 1 3 + J 2 5) (D Q) _ (weight_sum h) (by rw [LinearMap.add_apply, hv, hv, add_zero])
    refine h1.trans ?_
    congr 1
    simp; norm_num

end Weights

#print axioms gamma_entry
#print axioms five_eqs
end
end FCP.FiveCharges
