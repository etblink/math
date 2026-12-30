import CasimirAlgebra

/-! LOCAL CANDIDATE, not qualified. Action on a vector killed by the colour and rotation generators.

`θ` are 48 normalized Majorana operators on any complex vector space, `v` satisfies `S_ij v = 0` and
`C_a v = 0`. Then
* `K2`:  `Σ_p K_p K_p v = 1440 v`;
* `K2K`: `Σ_p K_p K_p K_q v = 1288 K_q v`;
* `KKK`: `Σ_p K_p K_q K_p v = 1264 K_q v`;
* `ward_v`: `Σ_q (2 θᵀF_pqθ - 16 δ_pq) K_q v = -16 K_p v`. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.SeedAction
noncomputable section
open Finset FCP.CarBilinear FCP.ColourSpin FCP.CasimirAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {θ : Idx → Module.End ℂ V}
variable (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0)
variable {v : V} (hS : ∀ i j, S θ i j v = 0) (hC : ∀ a, C θ a v = 0)
include car hS hC

theorem at_v {P Q : Module.End ℂ V} (h : P = Q) (w : V) : P w = Q w := by rw [h]

theorem K2 : ∑ p, K θ p (K θ p v) = (1440 : ℂ) • v := by
  have h := at_v car hS hC (casimir car) v
  have hs (i j : Fin 9) : (if i < j then S θ i j * S θ i j else 0 : Module.End ℂ V) v = 0 := by
    split_ifs
    · rw [Module.End.mul_apply, hS, map_zero]
    · rfl
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, hs, hC,
    map_zero, sum_const_zero, smul_zero, add_zero] at h
  exact h

theorem K2K (q : Fin 9 × Fin 3) : ∑ p, K θ p (K θ p (K θ q v)) = (1288 : ℂ) • K θ q v := by
  have h := at_v car hS hC (casimir car) (K θ q v)
  have h1 := at_v car hS hC (double_S car q) v
  have h2 := at_v car hS hC (double_C car q) v
  have e1 (i j : Fin 9) : (if i < j then S θ i j * (S θ i j * K θ q - K θ q * S θ i j) - (S θ i j * K θ q - K θ q * S θ i j) * S θ i j else 0 : Module.End ℂ V) v =
      (if i < j then S θ i j * S θ i j else 0 : Module.End ℂ V) (K θ q v) := by
    split_ifs
    · simp only [LinearMap.sub_apply, Module.End.mul_apply, hS, map_zero, sub_zero]
    · rfl
  simp only [LinearMap.sum_apply, e1] at h1
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, hC, map_zero, sub_zero, LinearMap.smul_apply] at h2
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply] at h
  rw [h2] at h
  have h1' : ∑ i : Fin 9, ∑ j : Fin 9, (if i < j then S θ i j * S θ i j else 0 : Module.End ℂ V) (K θ q v) = (128 : ℂ) • K θ q v := h1
  rw [h1'] at h
  linear_combination (norm := module) h

theorem KKK (q : Fin 9 × Fin 3) : ∑ p, K θ p (K θ q (K θ p v)) = (1264 : ℂ) • K θ q v := by
  have h := at_v car hS hC (double_K car q) v
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_sub] at h
  have e (p) : K θ p (K θ p (K θ q v)) - K θ p (K θ q (K θ p v)) - (K θ p (K θ q (K θ p v)) - K θ q (K θ p (K θ p v))) =
      K θ p (K θ p (K θ q v)) + K θ q (K θ p (K θ p v)) - (2 : ℂ) • K θ p (K θ q (K θ p v)) := by module
  simp only [e, sum_sub_distrib, sum_add_distrib, ← smul_sum] at h
  rw [K2K car hS hC, ← map_sum, K2 car hS hC, map_smul] at h
  have h' : (2 : ℂ) • ∑ p, K θ p (K θ q (K θ p v)) = (2 : ℂ) • (1264 : ℂ) • K θ q v := by
    linear_combination (norm := module) -h
  exact smul_right_injective V (two_ne_zero (α := ℂ)) h'

/-- The correction coefficient `2 θᵀF_pqθ - 16 δ_pq`. -/
def Bpq (θ : Idx → Module.End ℂ V) (p q : Fin 9 × Fin 3) : Module.End ℂ V := (2 : ℂ) • D θ (F p q) - (if p = q then 16 else 0 : ℂ) • 1

/-- **The Ward identity on the vector.** -/
theorem ward_v (p : Fin 9 × Fin 3) : ∑ q, Bpq θ p q (K θ q v) = (-16 : ℂ) • K θ p v := by
  obtain ⟨i, a⟩ := p
  have t1 : ∑ q, (K θ (i, a) * K θ q - K θ q * K θ (i, a)) (K θ q v) = (176 : ℂ) • K θ (i, a) v := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, sum_sub_distrib]
    rw [← map_sum, K2 car hS hC, KKK car hS hC, map_smul]; module
  have t2 : ∑ q : Fin 9 × Fin 3, (if a = q.2 then S θ i q.1 else 0 : Module.End ℂ V) (K θ q v) = (32 * Complex.I) • K θ (i, a) v := by
    rw [Fintype.sum_prod_type]
    have e (j : Fin 9) : ∑ b : Fin 3, (if a = (j, b).2 then S θ i (j, b).1 else 0 : Module.End ℂ V) (K θ (j, b) v) = (if i = j then 0 else 4 * Complex.I) • K θ (i, a) v := by
      rw [sum_eq_single a (fun b _ hb => by rw [ite_eq_right (Ne.symm hb)]; rfl) (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
      by_cases hij : i = j
      · rw [ite_eq_left hij, zero_smul]; unfold S; rw [ite_eq_left hij]; rfl
      · have h := at_v car hS hC (S_K car hij j a) v
        rw [ite_eq_left rfl, ite_eq_right hij, sub_zero, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hS, map_zero, sub_zero] at h
        rw [h, ite_eq_right hij]; rfl
    rw [sum_congr rfl fun j _ => e j, ← sum_smul]; congr 1
    rw [← sum_erase_add _ _ (mem_univ i), ite_eq_left rfl, sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj).symm, sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have t3 : ∑ q : Fin 9 × Fin 3, (if i = q.1 then ∑ c, (eps a q.2 c : ℂ) • C θ c else 0 : Module.End ℂ V) (K θ q v) = (4 * Complex.I) • K θ (i, a) v := by
    rw [Fintype.sum_prod_type, sum_eq_single i (fun j _ hj => sum_eq_zero fun b _ => by rw [ite_eq_right (Ne.symm hj)]; rfl) (fun h => absurd (mem_univ _) h)]
    simp only [ite_true]
    have e (c b : Fin 3) : C θ c (K θ (i, b) v) = (-2 * Complex.I) • ∑ d, (eps c b d : ℂ) • K θ (i, d) v := by
      have h := at_v car hS hC (C_K car c i b) v
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hC, map_zero, sub_zero] at h
      rw [h]; simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, e, smul_sum, smul_smul]
    have r : ∀ f : Fin 3 → Fin 3 → Fin 3 → V, ∑ b, ∑ c, ∑ d, f b c d = ∑ d, ∑ b, ∑ c, f b c d := fun f => by
      rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
    rw [r]; simp only [← sum_smul]
    have k : ∀ a d : Fin 3, ∑ b, ∑ c, eps a b c * eps c b d = if d = a then -2 else 0 := by decide
    have k' (d : Fin 3) : ∑ b, ∑ c, (eps a b c : ℂ) * (-2 * Complex.I * (eps c b d : ℂ)) = if d = a then 4 * Complex.I else 0 := by
      have := congrArg (Int.cast : ℤ → ℂ) (k a d)
      push_cast at this
      calc _ = (-2 * Complex.I) * ∑ b, ∑ c, (eps a b c : ℂ) * (eps c b d : ℂ) := by
            simp only [mul_sum]; exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
        _ = _ := by rw [this]; split_ifs <;> ring
    simp only [k', ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  have hq (q) : Bpq θ (i, a) q (K θ q v) = (-1 / 2 : ℂ) • (K θ (i, a) * K θ q - K θ q * K θ (i, a)) (K θ q v) + (-2 * Complex.I) •
      ((if a = q.2 then S θ i q.1 else 0 : Module.End ℂ V) (K θ q v) + (if i = q.1 then ∑ c, (eps a q.2 c : ℂ) • C θ c else 0 : Module.End ℂ V) (K θ q v)) := by
    unfold Bpq; rw [ward car]; rfl
  simp only [hq, sum_add_distrib, ← smul_sum]
  rw [t1, t2, t3, ← add_smul, smul_smul, smul_smul, ← add_smul]
  congr 1; linear_combination (-72) * Complex.I_mul_I

#print axioms K2
#print axioms K2K
#print axioms KKK
#print axioms ward_v

end
end FCP.SeedAction
