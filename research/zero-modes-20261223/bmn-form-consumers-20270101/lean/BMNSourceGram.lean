import BMNRealGram
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G3OriginalChargeNormalOrderProbe

/-! Actual h=1 source charge binding. The two square-action hypotheses
are precisely the core gauge-cancellation interfaces, not assumptions
about the output of the charge being torus fixed. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNOdd
open scoped BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

theorem source_gram (M : AlgebraData N) (f : SmoothCore N)
    (hdiag : ∀ a b, M.charge a (M.charge a f) = M.charge b (M.charge b f))
    (hmix : ∀ a b, a ≠ b → M.charge a (M.charge b f) + M.charge b (M.charge a f) = 0) :
    (∀ a, ‖coreToL2 (M.charge a f)‖ ^ 2 = ‖coreToL2 (M.charge 0 f)‖ ^ 2) ∧
    (∀ a b, a ≠ b →
      inner ℂ (coreToL2 (M.charge a f)) (coreToL2 (M.charge b f)) +
      inner ℂ (coreToL2 (M.charge b f)) (coreToL2 (M.charge a f)) = 0) := by
  constructor
  · intro a
    have ha := M.charge_symmetric a f (M.charge a f)
    have hb := M.charge_symmetric 0 f (M.charge 0 f)
    rw [hdiag a 0] at ha
    have hr := congrArg Complex.re (ha.trans hb.symm)
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
      (hr.trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))
  · intro a b hab
    rw [M.charge_symmetric a f (M.charge b f), M.charge_symmetric b f (M.charge a f),
      ← inner_add_right, ← map_add, hmix a b hab, map_zero, inner_zero_right]

theorem source_common_norm (M : AlgebraData N) (f : SmoothCore N)
    (w : SpinIndex → ℝ) (hw : ∑ α, w α ^ 2 = 1)
    (hdiag : ∀ a b, M.charge a (M.charge a f) = M.charge b (M.charge b f))
    (hmix : ∀ a b, a ≠ b → M.charge a (M.charge b f) + M.charge b (M.charge a f) = 0) :
    ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 =
      ‖coreToL2 (M.charge 0 f)‖ ^ 2 := by
  have h := source_gram M f hdiag hmix
  simp only [sourceAllSpinorCharge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact unit_real_combination _ w _ hw h.1 h.2

/-- The same common norm is the existing coreForm, which averages all
sixteen literal source charges. -/
theorem source_common_coreForm (M : AlgebraData N) (f : SmoothCore N)
    (w : SpinIndex → ℝ) (hw : ∑ α, w α ^ 2 = 1)
    (hdiag : ∀ a b, M.charge a (M.charge a f) = M.charge b (M.charge b f))
    (hmix : ∀ a b, a ≠ b → M.charge a (M.charge b f) + M.charge b (M.charge a f) = 0) :
    ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 = M.coreForm f := by
  rw [source_common_norm M f w hw hdiag hmix]
  unfold AlgebraData.coreForm
  simp only [(source_gram M f hdiag hmix).1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end FCP.BMNOdd
#print axioms FCP.BMNOdd.source_gram
#print axioms FCP.BMNOdd.source_common_norm
#print axioms FCP.BMNOdd.source_common_coreForm
