import GramAnchor
import MixedVectors

/-! LOCAL CANDIDATE, not qualified. The multiplier `mixedP` at the anchor, for arbitrary complex polarizations `z, w : Fin 9 → ℂ`.

`polar`: `Σ_ab Alt(γ⁸,γ^z,γ^w)_ab R_a R_b Z = Σ_{i,j<8} z_i w_j v_ij` when `R_b = ε_b θ⁰_b`; the components along axis 8 drop out.
`anchor_norm`: `‖mixedP z w Z‖² = 16 ‖Z‖² |z_8|^(2(2m+1)) (|z'|²|w'|² − |⟨z',w'⟩|²)`, `z', w'` the transverse parts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FCP.GramAnchor
noncomputable section
open Matrix Finset Complex FCP.MixedAlgebra FCP.GramAlgebra FCP.GramHilbert

section Alt
variable {n α : Type*} [Fintype n] [DecidableEq n]

theorem alt3_sum_second (t : Finset α) (r : α → ℂ) (a : Matrix n n ℂ) (b : α → Matrix n n ℂ) (c : Matrix n n ℂ) : alt3 a (∑ i ∈ t, r i • b i) c = ∑ i ∈ t, r i • alt3 a (b i) c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [alt3]
  | insert i t hi ih =>
    have e : ∀ x y : Matrix n n ℂ, alt3 a (r i • x + y) c = r i • alt3 a x c + alt3 a y c := fun x y => by
      unfold alt3; simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_add, Matrix.add_mul]; module
    rw [sum_insert hi, sum_insert hi, e, ih]

theorem alt3_sum_third (t : Finset α) (r : α → ℂ) (a b : Matrix n n ℂ) (c : α → Matrix n n ℂ) : alt3 a b (∑ i ∈ t, r i • c i) = ∑ i ∈ t, r i • alt3 a b (c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [alt3]
  | insert i t hi ih =>
    have e : ∀ x y : Matrix n n ℂ, alt3 a b (r i • x + y) = r i • alt3 a b x + alt3 a b y := fun x y => by
      unfold alt3; simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_add, Matrix.add_mul]; module
    rw [sum_insert hi, sum_insert hi, e, ih]

theorem alt3_drop (a b c : Matrix n n ℂ) (r t : ℂ) : alt3 a (r • a + b) (t • a + c) = alt3 a b c := by
  unfold alt3; simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; module
theorem alt3_neg (a b c : Matrix n n ℂ) : alt3 a (-b) (-c) = alt3 a b c := by unfold alt3; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
end Alt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {θ : Fin 16 → Fin 3 → H →L[ℂ] H} {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ} {ε : Fin 16 → ℝ} {S : Finset (Fin 16)}

/-- The transverse part of `γ^z`. -/
def tv (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (z : Fin 9 → ℂ) : Matrix (Fin 16) (Fin 16) ℂ := ∑ i : Fin 8, z (up i) • γ (up i)
theorem gv_split (z : Fin 9 → ℂ) : gv γ z = z 8 • γ 8 + tv γ z := by
  unfold gv tv; rw [Fin.sum_univ_castSucc, add_comm]; rfl

namespace Anchor
variable (h : Anchor θ γ ε S)
include h

theorem square8 : γ 8 * γ 8 = 1 := by
  have := h.cliff 8 8
  rw [ite_eq_left rfl, ← two_smul ℂ] at this
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) this

theorem flip8 (z : Fin 9 → ℂ) : γ 8 * gv γ z * γ 8 = z 8 • γ 8 + -tv γ z := by
  have e : γ 8 * tv γ z * γ 8 = -tv γ z := by
    unfold tv
    rw [Matrix.mul_sum, Matrix.sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, anti h.cliff (up_ne i).symm, Matrix.neg_mul, Matrix.mul_assoc, h.square8, Matrix.mul_one, smul_neg]
  rw [gv_split, Matrix.mul_add, Matrix.add_mul, e, mul_smul_comm, smul_mul_assoc, h.square8, Matrix.one_mul]

theorem flip_alt (z w : Fin 9 → ℂ) : γ 8 * alt3 (γ 8) (gv γ z) (gv γ w) * γ 8 = alt3 (γ 8) (tv γ z) (tv γ w) := by
  have s8 : (γ 8)ᵀ * γ 8 = 1 := by rw [h.sym, h.square8]
  have c := conj_alt3 s8 (γ 8) (gv γ z) (gv γ w)
  rw [h.sym, h.flip8, h.flip8, h.square8, Matrix.one_mul, alt3_drop, alt3_neg] at c
  exact c

/-- **Polarization.** -/
theorem polar {R : Fin 16 → Module.End ℂ H} (hR : ∀ b v, R b v = (ε b : ℂ) • θ b 0 v) (z w : Fin 9 → ℂ) (Z : H) :
    quad R (alt3 (γ 8) (gv γ z) (gv γ w)) Z = ∑ i, ∑ j, (z (up i) * w (up j)) • vec θ γ Z i j := by
  have e1 : ∀ B : Matrix (Fin 16) (Fin 16) ℂ, quad R B Z = quad (fun s => θ s 0) (γ 8 * B * γ 8) Z := fun B => by
    simp only [quad, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, _root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hR a, hR b, map_smul, smul_smul, smul_smul, h.diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    congr 1; ring
  rw [e1, h.flip_alt]
  unfold tv
  rw [alt3_sum_second, quad_sum, _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [alt3_sum_third, smul_sum, quad_sum, _root_.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, quad_smul]; rfl

/-- **The norm of the multiplier at the anchor, for arbitrary polarizations.** -/
theorem anchor_norm {R : Fin 16 → Module.End ℂ H} (hR : ∀ b v, R b v = (ε b : ℂ) • θ b 0 v) {c : Fin 9 → Fin 3 → ℂ} (hc : ∀ k A, c k A = if k = 8 ∧ A = 0 then 1 else 0) {Z : H}
    (hz : ∀ i j : Fin 8, i ≠ j → quad (fun s => θ s 0) (γ (up i) * γ (up j)) Z = 0) (m : ℕ) (z w : Fin 9 → ℂ) :
    ‖mixedP γ c R m z w Z‖ ^ 2 = 16 * ‖Z‖ ^ 2 * (‖z 8‖ ^ 2) ^ (2 * m + 1) * ((∑ i, ‖z (up i)‖ ^ 2) * (∑ i, ‖w (up i)‖ ^ 2) - ‖∑ i, (starRingEnd ℂ) (z (up i)) * w (up i)‖ ^ 2) := by
  have r : ∀ k l, ∑ A, c k A * c l A = (if k = 8 then 1 else 0) * (if l = 8 then 1 else 0) := fun k l => by
    simp only [hc]
    rw [sum_eq_single (0 : Fin 3) (fun A _ hA => by simp [hA]) (fun h => absurd (mem_univ _) h)]
    simp
  have r1 : ∑ k, ∑ l, z k * z l * ∑ A, c k A * c l A = z 8 * z 8 := by
    simp only [r]
    rw [sum_eq_single (8 : Fin 9) (fun k _ hk => sum_eq_zero fun l _ => by rw [ite_eq_right hk]; ring) (fun h => absurd (mem_univ _) h),
      sum_eq_single (8 : Fin 9) (fun l _ hl => by rw [ite_eq_right hl]; ring) (fun h => absurd (mem_univ _) h), ite_eq_left rfl]; ring
  have r2 : ∀ j, ∑ k, z k * ∑ A, c k A * c j A = if j = 8 then z 8 else 0 := fun j => by
    simp only [r]
    rw [sum_eq_single (8 : Fin 9) (fun k _ hk => by rw [ite_eq_right hk]; ring) (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
    split_ifs <;> ring
  have v : mixedP γ c R m z w Z = ((z 8 * z 8) ^ m * z 8) • ∑ i, ∑ j, (z (up i) * w (up j)) • vec θ γ Z i j := by
    unfold mixedP
    rw [mixed_scalar, r1, LinearMap.smul_apply, LinearMap.sum_apply, sum_eq_single (8 : Fin 9) (fun j _ hj => by rw [r2, ite_eq_right hj, zero_smul, LinearMap.zero_apply]) (fun h => absurd (mem_univ _) h),
      r2, ite_eq_left rfl, LinearMap.smul_apply, h.polar hR, smul_smul]
  rw [v, norm_smul, mul_pow, h.gram_contraction hz fun i => z (up i)]
  have n : ‖(z 8 * z 8) ^ m * z 8‖ ^ 2 = (‖z 8‖ ^ 2) ^ (2 * m + 1) := by
    rw [norm_mul, norm_pow, norm_mul]; ring
  rw [n]; ring
end Anchor

#print axioms Anchor.polar
#print axioms Anchor.anchor_norm
end
end FCP.GramAnchor
