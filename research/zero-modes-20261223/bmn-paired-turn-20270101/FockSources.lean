import SourceBinding
import OccupationParity
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2FermionF2Probe
namespace FCP.BFSSSU2GaugeG1A
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSFermionF1 FCP.BFSSFermionF2


/-- Split the sixteen spin labels into eight complex-mode pairs.
Using finProdFinEquiv avoids the unspecified ordering of equivFin. -/
noncomputable def spinPairEquiv : SpinIndex ≃ (Fin 8 × Fin 2) :=
  (finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)).symm

/-- An explicit eight-by-three labeling of all twenty-four Fock modes. -/
noncomputable def colorModeEquiv :
    (Fin 8 × ColorIndex 2) ≃ Fin 24 :=
  finProdFinEquiv

/-- The exact 48-label map: same mode for spin pair j and color A. -/
noncomputable def pairedLabelEquiv :
    (SpinIndex × ColorIndex 2) ≃ (Fin 24 × Fin 2) where
  toFun p :=
    (colorModeEquiv ((spinPairEquiv p.1).1, p.2), (spinPairEquiv p.1).2)
  invFun p :=
    (spinPairEquiv.symm ((colorModeEquiv.symm p.1).1, p.2),
      (colorModeEquiv.symm p.1).2)
  left_inv := by
    rintro ⟨α, A⟩
    simp
  right_inv := by
    rintro ⟨m, r⟩
    simp

/-- Even spin label selects the real Majorana of the mode (j,A). -/
theorem pairedLabel_even (j : Fin 8) (A : ColorIndex 2) :
    pairedLabelEquiv (spinPairEquiv.symm (j, (0 : Fin 2)), A) =
      (colorModeEquiv (j,A), (0 : Fin 2)) := by
  simp [pairedLabelEquiv]

/-- Odd spin label selects the imaginary Majorana of the SAME mode. -/
theorem pairedLabel_odd (j : Fin 8) (A : ColorIndex 2) :
    pairedLabelEquiv (spinPairEquiv.symm (j, (1 : Fin 2)), A) =
      (colorModeEquiv (j,A), (1 : Fin 2)) := by
  simp [pairedLabelEquiv]

/-- The actual accepted self-adjoint Majoranas, explicitly relabeled. -/
noncomputable def pairedTheta (α : SpinIndex) (A : ColorIndex 2) :
    Fermion 2 →L[ℂ] Fermion 2 :=
  majoranaCandidate (pairedLabelEquiv (α,A))

theorem pairedTheta_even (j : Fin 8) (A : ColorIndex 2) :
    pairedTheta (spinPairEquiv.symm (j, (0 : Fin 2))) A =
      majorana0 (colorModeEquiv (j,A)) := by
  rw [pairedTheta, pairedLabel_even]
  simp [majoranaCandidate]

theorem pairedTheta_odd (j : Fin 8) (A : ColorIndex 2) :
    pairedTheta (spinPairEquiv.symm (j, (1 : Fin 2))) A =
      majorana1 (colorModeEquiv (j,A)) := by
  rw [pairedTheta, pairedLabel_odd]
  simp [majoranaCandidate]

end
end FCP.BFSSSU2GaugeG1A
