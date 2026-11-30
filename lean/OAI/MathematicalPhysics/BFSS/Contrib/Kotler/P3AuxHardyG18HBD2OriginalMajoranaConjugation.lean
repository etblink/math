import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD0ConditionalNativeIntertwining
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD1OriginalScaledCommutator

/-! Bind original finite intertwining to conjugation by the same plane unitary. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD2
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD0 FCP.BFSSP3AuxHardyG18HBD1
open scoped BigOperators

/-- Cancel on the right with the adjoint of the original unitary type. -/
theorem conjugation_of_intertwining (U : unitary Op) (X Y : Op)
    (h : (U : Op) * X = Y * (U : Op)) :
    (U : Op) * X * star (U : Op) = Y := by
  have hU : (U : Op) * star (U : Op) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  calc
    (U : Op) * X * star (U : Op) = Y * (U : Op) * star (U : Op) :=
      congrArg (fun Z : Op => Z * star (U : Op)) h
    _ = Y * ((U : Op) * star (U : Op)) :=
      mul_assoc Y (U : Op) (star (U : Op))
    _ = Y * 1 := congrArg (fun Z : Op => Y * Z) hU
    _ = Y := mul_one Y

attribute [local irreducible] sourceNormalizedGamma planeK

set_option maxRecDepth 4096 in
set_option diagnostics true in
theorem plane_majorana_conjugation (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    (planeUnitary M i t : Op) * sourceNormalizedGamma q *
      star (planeUnitary M i t : Op) =
      ∑ p : Source48Label,
        (NormedSpace.exp (planeCoefficients M i t)) p q • sourceNormalizedGamma p := by
  let U : unitary Op := planeUnitary M i t
  let Y : Op := ∑ p : Source48Label,
    (NormedSpace.exp (planeCoefficients M i t)) p q • sourceNormalizedGamma p
  have h : (U : Op) * sourceNormalizedGamma q = Y * (U : Op) :=
    plane_intertwine_of_scaled_commutator M i t
      (planeCoefficients M i t) (scaled_plane_commutator M i t) q
  exact conjugation_of_intertwining U (sourceNormalizedGamma q) Y h

#print axioms conjugation_of_intertwining
#print axioms plane_majorana_conjugation
end
end FCP.BFSSP3AuxHardyG18HBD2
