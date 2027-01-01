import BMNAngularSquare
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BMNR1 FCP.BFSSSU2PhysicalDomainL6G3

/-- Real linear combinations need only the real cross-pairing to vanish.
The individual complex inner products may be nonzero. -/
theorem unit_real_combination {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) (w : ι → ℝ) (q : ℝ)
    (hw : ∑ a, w a * w a = 1)
    (hd : ∀ a, ‖v a‖^2 = q)
    (ha : ∀ a b, a ≠ b → inner ℂ (v a) (v b) + inner ℂ (v b) (v a) = 0) :
    ‖∑ a, (w a : ℂ) • v a‖^2 = q := by
  have hr (a b : ι) : (inner ℂ (v a) (v b)).re = if a = b then q else 0 := by
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl, ← hd a]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    · rw [ite_eq_right h]
      have g := congrArg Complex.re (ha a b h)
      rw [Complex.add_re, Complex.zero_re, ← inner_conj_symm (𝕜 := ℂ) (v b) (v a), Complex.conj_re] at g
      linarith
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Finset.mul_sum]
  change (∑ a, ∑ b, (w a : ℂ) * ((w b : ℂ) * inner ℂ (v b) (v a))).re = q
  have re_sum_real (u : ι → ℂ) : (∑ a, u a).re = ∑ a, (u a).re :=
    map_sum Complex.reCLM u Finset.univ
  simp only [re_sum_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ = (∑ a, w a * w a) * q := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
    _ = q := by rw [hw, one_mul]

/-- At h=1 the three normalized spinors have the same norm square
whenever the actual basis-charge norms and mixed pairings do.
These are the precise interface premises for CSQ-F2 and CELL1. -/
theorem source_massless_common_norm {N : ℕ} (M : AlgebraData N)
    (hG : ∀ i, M.gamma i = G i) (f : SmoothCore N) (q : ℝ)
    (hd : ∀ a, ‖coreToL2 (M.charge a f)‖^2 = q)
    (ha : ∀ a b, a ≠ b →
      inner ℂ (coreToL2 (M.charge a f)) (coreToL2 (M.charge b f)) +
      inner ℂ (coreToL2 (M.charge b f)) (coreToL2 (M.charge a f)) = 0) :
    ∀ k, ‖coreToL2 (masslessH M k 1 f)‖^2 = q := by
  intro k
  rw [masslessH_one M hG]
  simp only [sourceAllSpinorCharge, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  exact unit_real_combination _ (unitV k) q (unitV_norm k) hd ha

#print axioms unit_real_combination
#print axioms source_massless_common_norm
