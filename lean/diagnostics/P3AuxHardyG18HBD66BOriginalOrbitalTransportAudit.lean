import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD66BOriginalOrbitalTransport

/-! The literal `(0,1)` velocity on the original bosonic carrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD66BIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD66B

theorem original_zero_one_orbital_curve (X : Boson 2) :
    HasDerivAt (fun t : ℝ => (orbitalPlaneIsometry 1 (Real.pi / 2)).symm
      (orbitalPlaneIsometry 0 t (orbitalPlaneIsometry 1 (Real.pi / 2) X)))
      (WithLp.toLp 2 (fun p : SpaceIndex × ColorIndex 2 =>
        if p.1 = 0 then -X (1, p.2) else if p.1 = 1 then X (0, p.2) else 0)) 0 := by
  exact conjugatedOrbitalCurve_hasDerivAt_zero 0 1 (by decide) (by decide) (by decide) X

#print axioms original_zero_one_orbital_curve
end
end FCP.BFSSP3AuxHardyG18HBD66BIndependent
