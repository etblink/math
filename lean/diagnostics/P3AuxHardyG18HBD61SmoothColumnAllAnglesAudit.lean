import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD61SmoothColumnAllAngles

/-! Independent all-angle covariance on the original literal (0,8) plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD61Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD46
open FCP.BFSSP3AuxHardyG18HBD61

theorem original_paired_plane_zero_all_angles (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (t : ℝ) (a : SpinIndex) (X : Boson 2) :
    planeFiber pairedAlgebraData 0 t (η a (orbitalPlaneIsometry 0 t X)) =
      momentColumn (fun b Y => η b Y)
        (fun b => (↑(realSpinPlaneRotation pairedAlgebraData 0 t b a) : ℂ)) X :=
  pairedPlaneColumn_pointwise η hc ⟨0, by decide⟩ t a X

#print axioms original_paired_plane_zero_all_angles
end
end FCP.BFSSP3AuxHardyG18HBD61Independent
