import LiteralDeformed
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG4K9DSourcePotentialMultiplierProbe
namespace FCP.BMNMassCov
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG4K9D
open scoped BigOperators
variable {N : ℕ}
theorem literal_deformed_eq (M : AlgebraData N) (m : ℝ) (a : SpinIndex) (f : SmoothCore N) :
    M.deformedCoreCharge 1 m a f = nativeCharge M m a f :=
  literal_deformed_eq_of_base M (sourceUnconditionalCoreCharge_equal M) m a f

theorem literal_deformed_pairing (M : AlgebraData N) (m : ℝ) (a : SpinIndex) (f g : SmoothCore N) :
    inner ℂ (coreToL2 (M.deformedCoreCharge 1 m a f)) (coreToL2 g) =
      inner ℂ (coreToL2 f) (coreToL2 (M.deformedCoreCharge 1 m a g)) := by
  rw [literal_deformed_eq, literal_deformed_eq]
  exact nativeCharge_symmetric M m a f g

theorem nativeCoreGraph_literal (M : AlgebraData N) (m : ℝ) :
    (nativeCoreGraph M m : Set (MassGraphCarrier N)) =
      Set.range (fun f : SmoothCore N => (coreToL2 f,
        fun a => coreToL2 (M.deformedCoreCharge 1 m a f))) := by
  have h : (fun f : SmoothCore N => (coreToL2 f, fun a => coreToL2 (M.deformedCoreCharge 1 m a f))) =
      (coreToL2.prod (nativeChargeVector M m) : SmoothCore N → MassGraphCarrier N) := by
    funext f
    apply Prod.ext
    · rfl
    · funext a
      change coreToL2 (M.deformedCoreCharge 1 m a f) = coreToL2 (nativeCharge M m a f)
      rw [literal_deformed_eq]
  rw [h]
  rfl

theorem nativeClosedGraph_literal (M : AlgebraData N) (m : ℝ) :
    (nativeClosedGraph M m : Set (MassGraphCarrier N)) =
      closure (Set.range (fun f : SmoothCore N => (coreToL2 f,
        fun a => coreToL2 (M.deformedCoreCharge 1 m a f)))) := by
  change closure (nativeCoreGraph M m : Set (MassGraphCarrier N)) = _
  rw [nativeCoreGraph_literal]

#print axioms literal_deformed_eq
#print axioms literal_deformed_pairing
#print axioms nativeCoreGraph_literal
#print axioms nativeClosedGraph_literal
end
end FCP.BMNMassCov
