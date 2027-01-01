import DirectSourceEnergy
import DilationDomainTransport

/-! Transport common source energy to every positive coupling on any
domain characterized by pairs of spatial/fiber isometries. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
noncomputable section
open scoped BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

theorem dilate_pointwise_iff (s : ℝ) (hs : 0 < s) (f : SmoothCore N)
    (T : Boson N →ₗ[ℝ] Boson N) (A : Fermion N →ₗ[ℂ] Fermion N) :
    (∀ x : Boson N, dilate s hs f (T x) = A (dilate s hs f x)) ↔
    ∀ x : Boson N, f (T x) = A (f x) := by
  constructor
  · intro h x
    have hh := h (s⁻¹ • x)
    rw [dilate_apply, dilate_apply, ← T.map_smul, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul, A.map_smul] at hh
    have ht : ((normFactor N s : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (normFactor_pos (N := N) s hs).ne'
    exact (smul_right_injective (Fermion N) ht) hh
  · exact dilate_equivariant s hs f T A

theorem dilate_L2_equivariant_iff (s : ℝ) (hs : 0 < s) (f : SmoothCore N)
    (T : Boson N ≃ₗᵢ[ℝ] Boson N) (A : Fermion N ≃ₗᵢ[ℂ] Fermion N) :
    (Lp.compMeasurePreservingₗ ℂ T T.measurePreserving (coreToL2 (dilate s hs f)) =
      ContinuousLinearMap.compLpₗ 2 (volume : Measure (Boson N))
        A.toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 (dilate s hs f))) ↔
    (Lp.compMeasurePreservingₗ ℂ T T.measurePreserving (coreToL2 f) =
      ContinuousLinearMap.compLpₗ 2 (volume : Measure (Boson N))
        A.toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 f)) := by
  rw [coreToL2_equivariant_iff, coreToL2_equivariant_iff]
  exact dilate_pointwise_iff s hs f T.toLinearEquiv.toLinearMap A.toLinearEquiv.toLinearMap

def scaledSourceCharge (M : AlgebraData N) (h : ℝ) (w : SpinIndex → ℝ) : SourceEnd N :=
  weightedK M w + (h : ℂ) • weightedV M w

/-- Average of the actual sixteen scaled coordinate-charge energies. -/
def scaledSourceForm (M : AlgebraData N) (h : ℝ) (f : SmoothCore N) : ℝ :=
  (1 / 16 : ℝ) * ∑ a, ‖coreToL2 (scaledSourceCharge M h (FCP.BMNDirect.selector a) f)‖^2

theorem scaled_energy_dilate (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (w : SpinIndex → ℝ) (f : SmoothCore N) :
    ‖coreToL2 (scaledSourceCharge M (s^3) w (dilate s hs f))‖^2 =
      s^2 * ‖coreToL2 (sourceAllSpinorCharge M w f)‖^2 := by
  change ‖coreToL2 (weightedK M w (dilate s hs f) +
      ((s^3 : ℝ) : ℂ) • weightedV M w (dilate s hs f))‖ ^ 2 = _
  exact massless_source_energy M s hs w f

theorem scaledForm_dilate (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (f : SmoothCore N) :
    scaledSourceForm M (s^3) (dilate s hs f) = s^2 * M.coreForm f := by
  unfold scaledSourceForm AlgebraData.coreForm
  simp only [scaled_energy_dilate M s hs, FCP.BMNDirect.selector_charge, ← Finset.mul_sum]
  ring

/-- Direct transport of the common energy from h=1 to every h>0.
The input predicate is invariant under dilation in BOTH directions;
no assumption on gauge/torus equivariance of charge outputs is used. -/
theorem scaled_common_energy (M : AlgebraData N) (P : SmoothCore N → Prop)
    (hP : ∀ (s : ℝ) (hs : 0 < s) (f : SmoothCore N), P (dilate s hs f) ↔ P f)
    (hcommon : ∀ (f : SmoothCore N), P f → ∀ w : SpinIndex → ℝ,
      (∑ a, w a ^ 2) = 1 →
      ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 = M.coreForm f)
    (h : ℝ) (hh : 0 < h) (f : SmoothCore N) (hf : P f)
    (w : SpinIndex → ℝ) (hw : ∑ a, w a^2 = 1) :
    ‖coreToL2 (scaledSourceCharge M h w f)‖^2 = scaledSourceForm M h f := by
  obtain ⟨s, hs, he⟩ := positive_cube_root h hh
  obtain ⟨g, hg⟩ := dilate_surjective s hs f
  have hp : P g := (hP s hs g).mp (hg ▸ hf)
  rw [← he, ← hg, scaled_energy_dilate M s hs, scaledForm_dilate M s hs,
    hcommon g hp w hw]

end
end FCP.BMNDilation
#print axioms FCP.BMNDilation.dilate_pointwise_iff
#print axioms FCP.BMNDilation.dilate_L2_equivariant_iff
#print axioms FCP.BMNDilation.scaled_energy_dilate
#print axioms FCP.BMNDilation.scaledForm_dilate
#print axioms FCP.BMNDilation.scaled_common_energy
