import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G3OriginalChargeNormalOrderProbe

/-! A direct weighted-square consumer on the literal original smooth core.
It needs only the pointwise difference of equal-norm weighted squares,
not separate diagonal and mixed anticommutator proofs. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDirect
noncomputable section
open scoped BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

theorem weighted_symmetric (M : AlgebraData N) (w : SpinIndex → ℝ) :
    CoreSymmetric (sourceAllSpinorCharge M w) := by
  unfold sourceAllSpinorCharge
  apply coreSymmetric_sum
  intro a _
  exact coreSymmetric_real_smul (M.charge_symmetric a) (w a)

def selector (a : SpinIndex) (b : SpinIndex) : ℝ := if b = a then 1 else 0

theorem selector_unit (a : SpinIndex) : ∑ b, selector a b ^ 2 = 1 := by
  classical
  have h (b : SpinIndex) : selector a b ^ 2 = if b = a then 1 else 0 := by
    by_cases hb : b = a <;> simp [selector, hb]
  simp only [h]
  simp

theorem selector_charge (M : AlgebraData N) (a : SpinIndex) :
    sourceAllSpinorCharge M (selector a) = M.charge a := by
  unfold sourceAllSpinorCharge
  classical
  have h (b : SpinIndex) :
      (selector a b : ℂ) • M.charge b = if b = a then M.charge b else 0 := by
    by_cases hb : b = a <;> simp [selector, hb]
  simp only [h]
  simp

theorem symmetric_square_energy (A : SourceEnd N) (hA : CoreSymmetric A)
    (f : SmoothCore N) :
    ‖coreToL2 (A f)‖ ^ 2 = (inner ℂ (coreToL2 f) (coreToL2 ((A * A) f))).re := by
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (congrArg Complex.re (hA f (A f)))

theorem point_difference_energy (M : AlgebraData N) (w z : SpinIndex → ℝ)
    (f : SmoothCore N)
    (h : ∀ x : Boson N,
      ((sourceAllSpinorCharge M w * sourceAllSpinorCharge M w) f) x -
      ((sourceAllSpinorCharge M z * sourceAllSpinorCharge M z) f) x = 0) :
    ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 =
      ‖coreToL2 (sourceAllSpinorCharge M z f)‖ ^ 2 := by
  have he : (sourceAllSpinorCharge M w * sourceAllSpinorCharge M w) f =
      (sourceAllSpinorCharge M z * sourceAllSpinorCharge M z) f := by
    apply DFunLike.ext
    intro x
    exact sub_eq_zero.mp (h x)
  rw [symmetric_square_energy _ (weighted_symmetric M w),
      symmetric_square_energy _ (weighted_symmetric M z), he]

theorem direct_coreForm (M : AlgebraData N) (w : SpinIndex → ℝ)
    (hw : ∑ a, w a ^ 2 = 1) (f : SmoothCore N)
    (h : ∀ (z : SpinIndex → ℝ), (∑ a, w a ^ 2) = (∑ a, z a ^ 2) →
       ∀ x : Boson N,
      ((sourceAllSpinorCharge M w * sourceAllSpinorCharge M w) f) x -
      ((sourceAllSpinorCharge M z * sourceAllSpinorCharge M z) f) x = 0) :
    ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 = M.coreForm f := by
  have he (a : SpinIndex) : ‖coreToL2 (M.charge a f)‖ ^ 2 =
      ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 := by
    have hq := point_difference_energy M w (selector a) f (h (selector a) (hw.trans (selector_unit a).symm))
    rw [selector_charge] at hq
    exact hq.symm
  unfold AlgebraData.coreForm
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end
end FCP.BMNDirect
#print axioms FCP.BMNDirect.weighted_symmetric
#print axioms FCP.BMNDirect.selector_unit
#print axioms FCP.BMNDirect.selector_charge
#print axioms FCP.BMNDirect.symmetric_square_energy
#print axioms FCP.BMNDirect.point_difference_energy
#print axioms FCP.BMNDirect.direct_coreForm
