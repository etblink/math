import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52H3Trace
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD8OrbitalPlaneIsometry

/-! Independent consumer on the original orbital isometry and ordered H3 coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators Matrix

theorem original_h3_trace_plane_covariance (i : SpaceIndex) (t : ℝ)
    (X : Boson 2) (a b c : TrialColor) (k : SpaceIndex) :
    h3ProjectedTrace (trialCoordinates (orbitalPlaneIsometry i t X)) a b c k =
      ∑ l : SpaceIndex, realSpatialPlaneRotation i t l k *
        h3ProjectedTrace (trialCoordinates X) a b c l :=
  h3ProjectedTrace_spatial_transport (realSpatialPlaneRotation_orthogonal i t).2
    (fun j d => orbitalPlaneIsometry_apply i t X j d) a b c k

#print axioms original_h3_trace_plane_covariance

theorem original_h3_tensor_trace_expansion (X : Boson 2) (a b c : TrialColor)
    (i j k : SpaceIndex) :
    orderedH3Tensor (trialCoordinates X) a b c (i, j, k) =
      (if i = j then 1 else 0) * h3ProjectedTrace (trialCoordinates X) a b c k +
      (if i = k then 1 else 0) * h3ProjectedTrace (trialCoordinates X) a b c j +
      (if j = k then 1 else 0) * h3ProjectedTrace (trialCoordinates X) a b c i :=
  orderedH3Tensor_trace_formula (trialCoordinates X) a b c i j k

#print axioms original_h3_tensor_trace_expansion

end
end FCP.BFSSFixed52Independent
