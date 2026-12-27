import AllDirections

/-! LOCAL CANDIDATE, not qualified. The generator of a plane rotation is `i` times the rotation generator of the core. In a file of its own: in other contexts the elaborator runs out of memory. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace FCP.GenRot
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.ValleyForm FCP.ValleyBound FCP.ValleyChart FCP.WeightRestriction FCP.OddComponent FCP.SliceGap FCP.FibreGap
open FCP.SliceTypeBound (rot rot_eq)
local notation "M" => pairedAlgebraData
attribute [local irreducible] FCP.CoreRotation.rotation in
theorem gen_rot (i : SpaceIndex) (hi : i ≠ 8) (f : SmoothCore 2) : FCP.ZeroModeInvariance.gen i f = Complex.I • rot M i 8 f := by
  have e : rot M i 8 f = FCP.CoreRotation.rotation M i 8 f := congrArg (fun T : Module.End ℂ (SmoothCore 2) => T f) (rot_eq M hi)
  rw [e]; rfl
#print axioms gen_rot
end
end FCP.GenRot
