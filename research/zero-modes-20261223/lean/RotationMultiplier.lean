import OAI.MathematicalPhysics.BFSS.GammaWords

/-! LOCAL CANDIDATE, not qualified. Gamma-matrix facts for the Hasler-Hoppe / September 24 preprint operator
`Λ_α = Σ x_m (M^m θ)_α`, for any nine symmetric 16×16 matrices with the Clifford relations.

`multiplier i j m = (9 γ^m γ^iγ^j - 5 γ^iγ^j γ^m) / 224` is the published `(1/16)(δ_mi γ^j - δ_mj γ^i) + (1/56) γ^{ijm}`
(`multiplier_first`, `multiplier_second`, `multiplier_other`). The three facts used by the anticommutator identity are
`trace_kinetic`, `trace_potential`, `contraction`. -/
set_option autoImplicit false

namespace FCP.RotationMultiplier
noncomputable section
open Matrix OAI.BFSSGamma
variable (G : Space → Mat) (hG : ∀ i j, G i * G j + G j * G i = (if i = j then 2 else 0) • (1 : Mat))

def multiplier (i j m : Space) : Mat := (9 / 224 : ℝ) • (G m * (G i * G j)) - (5 / 224 : ℝ) • (G i * G j * G m)

include hG

theorem pass {i j : Space} (h : i ≠ j) (A : Mat) : G i * (G j * A) = -(G j * (G i * A)) := by
  rw [← mul_assoc, gamma_anti G hG h, neg_mul, mul_assoc]

theorem sq_pass (i : Space) (A : Mat) : G i * (G i * A) = A := by
  rw [← mul_assoc, gamma_sq G hG, one_mul]

theorem multiplier_first {i j : Space} (h : i ≠ j) : multiplier G i j i = (1 / 16 : ℝ) • G j := by
  unfold multiplier
  rw [sq_pass G hG, mul_assoc, gamma_anti G hG h.symm, mul_neg, sq_pass G hG]; module

theorem multiplier_second {i j : Space} (h : i ≠ j) : multiplier G i j j = -((1 / 16 : ℝ) • G i) := by
  unfold multiplier
  rw [pass G hG h.symm, gamma_sq G hG, mul_one, mul_assoc, gamma_sq G hG, mul_one]; module

theorem multiplier_other {i j m : Space} (hi : m ≠ i) (hj : m ≠ j) :
    multiplier G i j m = (1 / 56 : ℝ) • (G i * G j * G m) := by
  unfold multiplier
  rw [pass G hG hi, gamma_anti G hG hj, mul_neg, neg_neg, mul_assoc]; module

/-- A matrix anticommuting with some gamma matrix is traceless. -/
theorem trace_zero_of_anti (n : Space) (A : Mat) (h : G n * A = -(A * G n)) : trace A = 0 := by
  have h1 : trace (G n * A * G n) = trace A := trace_conj G hG n A
  rw [h, neg_mul, mul_assoc, gamma_sq G hG, mul_one, trace_neg] at h1
  linarith

theorem trace_two (i j : Space) : trace (G i * G j) = if i = j then 16 else 0 := by
  split_ifs with h
  · subst h; rw [gamma_sq G hG]; simp
  · refine trace_zero_of_anti G hG i _ ?_
    rw [mul_assoc, gamma_anti G hG (Ne.symm h), mul_neg, neg_neg]

/-- Trace of four gamma matrices with the last two distinct. -/
theorem trace_four (k m : Space) {i j : Space} (h : i ≠ j) : trace (G k * (G m * (G i * G j))) =
    (if m = i ∧ k = j then 16 else 0) - (if m = j ∧ k = i then 16 else 0) := by
  have anti2 : ∀ a b : Space, G a * G b = (if a = b then (2 : ℝ) else 0) • (1 : Mat) - G b * G a := fun a b => by
    rw [eq_sub_iff_add_eq, hG a b]; split_ifs <;> module
  -- cyclicity after moving `G k` through the other three
  have e : G k * (G m * (G i * G j)) = (if k = m then (2 : ℝ) else 0) • (G i * G j)
      - (if k = i then (2 : ℝ) else 0) • (G m * G j) + (if k = j then (2 : ℝ) else 0) • (G m * G i)
      - G m * (G i * G j) * G k := by
    have e1 : G k * (G m * (G i * G j)) = (if k = m then (2 : ℝ) else 0) • (G i * G j) - G m * (G k * (G i * G j)) := by
      rw [← mul_assoc, anti2 k m, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
    have e2 : G k * (G i * G j) = (if k = i then (2 : ℝ) else 0) • G j - G i * (G k * G j) := by
      rw [← mul_assoc, anti2 k i, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
    rw [e1, e2, anti2 k j]
    simp only [mul_sub, mul_smul_comm, mul_one, mul_assoc]
    abel
  have ht := congrArg trace e
  rw [trace_sub, trace_add, trace_sub, trace_smul, trace_smul, trace_smul, trace_mul_comm (G m * (G i * G j)) (G k),
    trace_two G hG, trace_two G hG, trace_two G hG] at ht
  simp only [ite_eq_right h, smul_eq_mul, mul_zero] at ht
  split_ifs at ht ⊢ <;> first | linarith | (exfalso; tauto)

theorem trace_kinetic {i j : Space} (h : i ≠ j) (k m : Space) : trace (G k * multiplier G i j m) =
    (if m = i ∧ k = j then 1 else 0) - (if m = j ∧ k = i then 1 else 0) := by
  have h1 : trace (G k * (G i * G j * G m)) = trace (G m * (G k * (G i * G j))) := by
    rw [← mul_assoc, trace_mul_comm]
  unfold multiplier
  rw [mul_sub, mul_smul_comm, mul_smul_comm, trace_sub, trace_smul, trace_smul, h1, trace_four G hG k m h,
    trace_four G hG m k h, smul_eq_mul, smul_eq_mul]
  have hn : ¬((m = i ∧ k = j) ∧ m = j ∧ k = i) := fun hh => h (hh.1.1.symm.trans hh.2.1)
  split_ifs <;> first | norm_num; done | (exfalso; tauto)

/-- A product of five gamma matrices is traceless: some ninth-direction matrix anticommutes with all of them. -/
theorem trace_five (a b c d f : Space) : trace (G a * (G b * (G c * (G d * G f)))) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : Space, n ∉ ({a, b, c, d, f} : Finset Space) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset Space) ⊆ {a, b, c, d, f} := fun n _ => hcon n
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_five
    simp at h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨ha, hb, hc, hd, hf⟩ := hn
  refine trace_zero_of_anti G hG n _ ?_
  rw [pass G hG ha, pass G hG hb, pass G hG hc, pass G hG hd, gamma_anti G hG hf]
  simp only [mul_neg, neg_neg, mul_assoc]

theorem trace_potential (i j k l m : Space) : trace (gammaTwo G k l * multiplier G i j m) = 0 := by
  unfold gammaTwo multiplier
  simp only [smul_mul_assoc, sub_mul, mul_sub, mul_smul_comm, mul_assoc, trace_smul, trace_sub, trace_five G hG,
    smul_zero, sub_self]

theorem contraction {i j : Space} (h : i ≠ j) : ∑ k, G k * multiplier G i j k = (1 / 4 : ℝ) • (G i * G j) := by
  have e : ∀ k, G k * multiplier G i j k = (1 / 56 : ℝ) • (G i * G j)
      + (if k = i then (5 / 112 : ℝ) • (G i * G j) else 0) + (if k = j then (5 / 112 : ℝ) • (G i * G j) else 0) := fun k => by
    by_cases h1 : k = i
    · subst h1
      rw [multiplier_first G hG h, ite_eq_left rfl, ite_eq_right h, mul_smul_comm]; module
    · by_cases h2 : k = j
      · subst h2
        rw [multiplier_second G hG h, ite_eq_left rfl, ite_eq_right h1, mul_neg, mul_smul_comm, gamma_anti G hG h1]; module
      · rw [multiplier_other G hG h1 h2, ite_eq_right h1, ite_eq_right h2, mul_smul_comm, mul_assoc, pass G hG h1,
          pass G hG h2, gamma_sq G hG]
        simp only [mul_neg, neg_neg, mul_one, add_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  module

#print axioms multiplier_first
#print axioms multiplier_second
#print axioms multiplier_other
#print axioms trace_kinetic
#print axioms trace_potential
#print axioms contraction
end
end FCP.RotationMultiplier
