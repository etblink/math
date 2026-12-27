import WaveStatements

/-! LOCAL, not part of the gate EPW1. Answers question 2 of the reading of 2026-12-26: the coordinates `turned g x`, by which `WaveStatements.value` rotates `h_m`, are the coordinates by which the original action `pairedRotationAction g` rotates states. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.Convention
noncomputable section
open OAI.BFSSQuantum MeasureTheory FCP.WaveStatements
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
open private pairedRotationL2_ae from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD32PairedRotationL2Action

/-- **The original action on a state `v`:** its value at `x` is the fermion factor of `g` applied to `v` at the turned coordinates. No hypothesis on `v`. -/
theorem action_ae (g : PairedRotationGroup) (v : FullL2 2) :
    (pairedRotationAction g v : Boson 2 → Fermion 2) =ᵐ[volume] fun x => ((g : RotationAmbient).2.2 : Fermion 2 →L[ℂ] Fermion 2) (v (WithLp.toLp 2 fun q => turned g x q.1 q.2)) := by
  filter_upwards [pairedRotationL2_ae (g : RotationAmbient) v] with x hx
  refine hx.trans ?_
  rw [FCP.Rotated.isometry_eq]
  rfl

/-- `value m g x` is `h_m` at the same turned coordinates. -/
theorem value_eq (m : ℕ) (g : PairedRotationGroup) (x : Boson 2) : value m g x = FCP.PartialWaves.wave m (WithLp.toLp 2 fun q => turned g x q.1 q.2) := rfl

#print axioms action_ae
#print axioms value_eq
end
end FCP.Convention
