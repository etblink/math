import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD41RegulatedCutoffCorrection

/-! Isolate the literal pointwise substitution of the four-plane eigenvalue. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60R3
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37
open FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD41

private theorem regulatedValue_split (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedAnticommutatorValue M ε f x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue M f x +
        originalRegulatedCutoffCorrectionValue M ε f x :=
  rfl

#check regulatedValue_split

private theorem eigen_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : ℝ) (z : E) :
    inner ℂ z ((w : ℂ) • ((2 : ℂ) • z)) = ((2 * (w * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change (w : ℂ) * (2 * (‖z‖ : ℂ) ^ 2) = _
  push_cast
  ring

#check eigen_inner

/-- Substitute the literal generator equation in a single original fiber pairing. -/
theorem originalRegulatedEigenTwo_pointwise (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2) (x : Boson 2)
    (hJ : originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x) =
      ((2 * (regulatedHardyWeight ε x * ‖f x‖ ^ 2) : ℝ) : ℂ) +
        inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x) := by
  let weight : ℝ := regulatedHardyWeight ε x
  let input : Fermion 2 := f x
  let generator : Fermion 2 := originalFourPlaneGeneratorValue M f x
  let cutoff : Fermion 2 := originalRegulatedCutoffCorrectionValue M ε f x
  have hweighted : (weight : ℂ) • generator = (weight : ℂ) • ((2 : ℂ) • input) :=
    congrArg (fun v : Fermion 2 => (weight : ℂ) • v) hJ
  calc
    _ = inner ℂ input ((weight : ℂ) • generator + cutoff) :=
      congrArg (inner ℂ input) (regulatedValue_split M ε f x)
    _ = inner ℂ input ((weight : ℂ) • ((2 : ℂ) • input) + cutoff) :=
      congrArg (fun v : Fermion 2 => inner ℂ input (v + cutoff)) hweighted
    _ = inner ℂ input ((weight : ℂ) • ((2 : ℂ) • input)) + inner ℂ input cutoff :=
      inner_add_right input ((weight : ℂ) • ((2 : ℂ) • input)) cutoff
    _ = _ := congrArg (fun z : ℂ => z + inner ℂ input cutoff) (eigen_inner weight input)

#print axioms originalRegulatedEigenTwo_pointwise
end
end FCP.BFSSP3AuxHardyG18HBD60R3
