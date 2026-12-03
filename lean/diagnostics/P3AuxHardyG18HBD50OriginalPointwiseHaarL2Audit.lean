import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD50PointwiseHaarL2

/-! The pointwise construction recovers the original full-Hilbert-space average. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD50Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD49 FCP.BFSSP3AuxHardyG18HBD50

theorem original_pointwise_column_average_toLp_eq (η : SpinIndex → SmoothCore 2)
    (R : ℝ) (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → η b X = 0)
    (a : SpinIndex) :
    ∃ h : MemLp (pairedPointwiseColumnAverage η a) 2 (volume : Measure (Boson 2)),
      h.toLp (pairedPointwiseColumnAverage η a) =
        pairedSpinColumnAverage (fun b => coreToL2 (η b)) a := by
  let u : FullL2 2 := pairedSpinColumnAverage (fun b => coreToL2 (η b)) a
  have hae : (u : Boson 2 → Fermion 2) =ᵐ[volume] pairedPointwiseColumnAverage η a :=
    pairedSpinColumnAverage_ae_eq_pointwise η R hη a
  have hmem : MemLp (pairedPointwiseColumnAverage η a) 2 (volume : Measure (Boson 2)) :=
    (memLp_congr_ae hae).mp (Lp.memLp u)
  refine ⟨hmem, Lp.ext ?_⟩
  exact (MemLp.coeFn_toLp hmem).trans hae.symm

#print axioms original_pointwise_column_average_toLp_eq

end
end FCP.BFSSP3AuxHardyG18HBD50Independent
