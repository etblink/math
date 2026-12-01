import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD31PairedCompactRotationGroup

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD31Independent
noncomputable section
open OAI.BFSSQuantum Set
open FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31

theorem original_paired_compact_carrier :
    CompactSpace (↥pairedCompactRotationGroup) :=
  pairedCompactRotationGroup_compact

set_option maxRecDepth 4096 in
theorem original_paired_simultaneous_orbit_limits
    (W : RotationAmbient → FullL2 2 → FullL2 2) (u y : FullL2 2)
    (hu : Continuous (fun g => W g u)) (hy : Continuous (fun g => W g y))
    (g : pairedCompactRotationGroup) :
    (W (g : RotationAmbient) u, W (g : RotationAmbient) y) ∈
      closure (Set.range fun w : List PairedPlaneStep =>
        (W (pairedRotationWord w) u, W (pairedRotationWord w) y)) :=
  pairedCompactRotation_eval_mem_wordClosure (fun k => (W k u, W k y)) (hu.prodMk hy) g

#print axioms original_paired_compact_carrier
#print axioms original_paired_simultaneous_orbit_limits
end
end FCP.BFSSP3AuxHardyG18HBD31Independent
