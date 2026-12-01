import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD23PairedOrbitalGaugeCommutation

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD23Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD23

set_option maxRecDepth 4096 in
theorem original_paired_orbital_gauge_coordinates (i : SpaceIndex) (t : ℝ)
    (g : GaugeGroup 2) (X : Boson 2) (k : SpaceIndex) (C : ColorIndex 2) :
    orbitalPlaneIsometry i t (pairedGaugeData.boson g X) (k, C) =
        pairedGaugeData.boson g (orbitalPlaneIsometry i t X) (k, C) ∧
    (orbitalPlaneIsometry i t).symm (pairedGaugeData.boson g X) (k, C) =
        pairedGaugeData.boson g ((orbitalPlaneIsometry i t).symm X) (k, C) :=
  ⟨congrArg (fun Y : Boson 2 => Y (k, C)) (pairedOrbitalGauge_commutes i t g X),
    congrArg (fun Y : Boson 2 => Y (k, C)) (pairedOrbitalGauge_symm_commutes i t g X)⟩

#print axioms original_paired_orbital_gauge_coordinates
end
end FCP.BFSSP3AuxHardyG18HBD23Independent
