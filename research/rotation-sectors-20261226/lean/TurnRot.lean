import TurnDerivative
import SliceTypeBound

/-! LOCAL CANDIDATE, not qualified. The derivative of the rotations of states at a core function, with the generators in the form used for highest weights. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace FCP.TurnRot
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.SliceTypeBound (rot rot_eq)

theorem turn_deriv (i : SpaceIndex) (hi : i ≠ 8) (φ : SmoothCore 2) (ψ : FullL2 2) :
    HasDerivAt (fun t : ℝ => (inner ℂ (pairedRotationL2 (pairedRotationGenerator (⟨i, hi⟩, t)) (coreToL2 φ)) ψ : ℂ)) (-Complex.I * inner ℂ (coreToL2 (rot pairedAlgebraData i 8 φ)) ψ) 0 := by
  have h := FCP.TurnDerivative.generator ⟨i, hi⟩ φ ψ
  rw [rot_eq pairedAlgebraData hi]; exact h
#print axioms turn_deriv
end
end FCP.TurnRot
