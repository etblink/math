import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD37RegulatedAnticommutator

/-! Discharge the regulated moment integrability and compose the qualified signed-turn results. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD43
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18D
open FCP.BFSSP3AuxHardyG18E FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37
open scoped BigOperators

private def axisWeight (ε : ℝ) (k : SpaceIndex) (X : Boson 2) : ℝ :=
  regulatedHardyWeight ε X ^ 2 * axisSquare k X

private theorem axisWeight_continuous {ε : ℝ} (hε : 0 < ε) (k : SpaceIndex) :
    Continuous (axisWeight ε k) := by
  have haxis : Continuous (axisSquare k) := by
    unfold axisSquare
    refine continuous_finsetSum Finset.univ (fun A _ => ?_)
    exact (PiLp.continuous_apply 2 (fun _ : SpaceIndex × ColorIndex 2 => ℝ) (k, A)).pow 2
  exact ((regulatedHardyWeight_contDiff hε).continuous.pow 2).mul haxis

private theorem radialWeight_isometry (ε : ℝ)
    (R : Boson 2 ≃ₗᵢ[ℝ] Boson 2) (X : Boson 2) :
    regulatedHardyWeight ε (R X) ^ 2 = regulatedHardyWeight ε X ^ 2 := by
  simp only [regulatedHardyWeight, originalRadialWeight_sq, R.norm_map]

private theorem regulated_momentEntry_integrable {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (k : SpaceIndex) (a b : SpinIndex) :
    Integrable (momentEntry (fun X => regulatedHardyWeight ε X ^ 2)
      (fun i X => η i X) k a b) := by
  let w : Boson 2 → ℂ := fun X => (axisWeight ε k X : ℂ)
  let g : Boson 2 → ℂ := fun X => inner ℂ (η a X) (η b X)
  have hw : Continuous w := Complex.continuous_ofReal.comp (axisWeight_continuous hε k)
  have hg : Continuous g := (η a).continuous.inner (η b).continuous
  have hgc : HasCompactSupport g :=
    (η a).hasCompactSupport.comp₂_left (η b).hasCompactSupport (by simp)
  change Integrable (w * g)
  exact (hw.mul hg).integrable_of_hasCompactSupport (hgc.mul_left (f := w))

#check regulated_momentEntry_integrable

private theorem regulated_columnMoment_integrable {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (v : SpinIndex → ℂ) (k : SpaceIndex) :
    Integrable (fun X : Boson 2 => axisWeight ε k X * ‖momentColumn (fun i Y => η i Y) v X‖ ^ 2) := by
  let f : SmoothCore 2 := ∑ a : SpinIndex, v a • η a
  have hf (X : Boson 2) : f X = momentColumn (fun i Y => η i Y) v X := by
    simp only [f, momentColumn, _root_.sum_apply, IsSMulApply.smul_apply]
  apply (weighted_core_square_integrable (axisWeight ε k) (axisWeight_continuous hε k) f).congr
  filter_upwards [] with X
  exact congrArg (fun z : Fermion 2 => axisWeight ε k X * ‖z‖ ^ 2) (hf X)

#check regulated_columnMoment_integrable

/-- The regulated ninth-axis share for smooth columns satisfying literal signed-turn covariance. -/
theorem originalRegulatedNinthMoment_of_turns (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (η : SpinIndex → SmoothCore 2) (v : SpinIndex → ℂ)
    (hhalf : ∀ i : SpaceIndex, i ≠ 8 → ∀ (a : SpinIndex) (X : Boson 2),
      halfFiber M i (η a (halfSpatial i X)) =
        momentColumn (fun j Y => η j Y) (fun j => halfSpin M i j a) X)
    (hquarter : ∀ i : SpaceIndex, i ≠ 8 → ∀ (a : SpinIndex) (X : Boson 2),
      quarterFiber M i (η a (quarterSpatial i X)) =
        momentColumn (fun j Y => η j Y) (fun j => quarterSpin M i j a) X) :
    (∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * axisSquare 8 X *
      ‖momentColumn (fun j Y => η j Y) v X‖ ^ 2) =
      (∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * ‖X‖ ^ 2 *
        ‖momentColumn (fun j Y => η j Y) v X‖ ^ 2) / 9 := by
  let w : Boson 2 → ℝ := fun X => regulatedHardyWeight ε X ^ 2
  let col : SpinIndex → Boson 2 → Fermion 2 := fun i X => η i X
  let A : CMat := momentMatrix w col 8
  let Q : SpaceIndex → CMat := quarterSpin M
  have hi (k : SpaceIndex) (a b : SpinIndex) : Integrable (momentEntry w col k a b) :=
    regulated_momentEntry_integrable hε η k a b
  have hd (k : SpaceIndex) :
      Integrable (fun X => w X * axisSquare k X * ‖momentColumn col v X‖ ^ 2) :=
    regulated_columnMoment_integrable hε η v k
  have hu (k : SpaceIndex) : (Q k).conjTranspose * Q k = 1 := quarterSpin_unitary M k
  have hc (i : SpaceIndex) : A * (M.gamma i * M.gamma 8).map Complex.ofReal =
      (M.gamma i * M.gamma 8).map Complex.ofReal * A := by
    change A * halfSpin M i = halfSpin M i * A
    by_cases hi8 : i = 8
    · subst i
      have h8 : halfSpin M 8 = 1 := by
        simpa [quarterSpin] using (quarterSpin_sq M (8 : SpaceIndex)).symm
      rw [h8, mul_one, one_mul]
    · have hcov : A = (halfSpin M i).conjTranspose * (A * halfSpin M i) :=
        momentMatrix_covariance w col 8 8 (halfSpatial i) (halfFiber M i) (halfSpin M i)
          (hi 8) (radialWeight_isometry ε (halfSpatial i)) (halfSpatial_axisSquare i 8)
          (hhalf i hi8)
      exact commutes_of_conjugation A (halfSpin M i) hcov (halfSpin_unitary M i)
  have he (k : SpaceIndex) :
      momentMatrix w col k = (Q k).conjTranspose * A * Q k := by
    by_cases hk8 : k = 8
    · subst k
      change A = (quarterSpin M 8).conjTranspose * A * quarterSpin M 8
      simp [quarterSpin]
    · have hcov : momentMatrix w col k = (Q k).conjTranspose * (A * Q k) :=
        momentMatrix_covariance w col 8 k (quarterSpatial k) (quarterFiber M k) (Q k)
          (hi 8) (radialWeight_isometry ε (quarterSpatial k)) (quarterSpatial_axisSquare k)
          (hquarter k hk8)
      exact hcov.trans (mul_assoc _ _ _).symm
  exact ninth_moment_of_compression M w col (fun k => (Q k).conjTranspose) Q v hi hd hc hu he

#print axioms originalRegulatedNinthMoment_of_turns
end
end FCP.BFSSP3AuxHardyG18HBD43
