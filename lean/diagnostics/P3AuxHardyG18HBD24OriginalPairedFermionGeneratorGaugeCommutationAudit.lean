import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD24PairedFermionGeneratorGaugeCommutation

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD24Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD24
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector

set_option maxRecDepth 4096 in
theorem original_paired_planeK_gauge_commutes (i : SpaceIndex) (g : GaugeGroup 2)
    (v : Fermion 2) :
    pairedGaugeData.fermion g
        (originalSource48BivectorK (planeMatrix pairedAlgebraData i) v) =
      originalSource48BivectorK (planeMatrix pairedAlgebraData i)
        (pairedGaugeData.fermion g v) :=
  pairedPlaneK_gauge_commutes i g v

#print axioms original_paired_planeK_gauge_commutes
end
end FCP.BFSSP3AuxHardyG18HBD24Independent
