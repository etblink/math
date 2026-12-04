import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3AOriginalPlaneColorSum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0B3AIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0B3A

/-- Independently instantiate the ordered color pair (2,1) with
arbitrary spin blocks. Verify the two separate input columns. -/
theorem originalPlane_axes_color_sum_reversed
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (originalPlaneWitness (sourceBlockColorAxis (j,s) (2 : Fin 3))
        (sourceBlockColorAxis (k,t) (1 : Fin 3)) ψ) =
      ∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
        ((FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B (2 : Fin 3) : ℂ) *
          (FCP.BFSSSU2GaugeG3A.adjointColorMatrix g C (1 : Fin 3) : ℂ)) •
          originalPlaneWitness (sourceBlockColorAxis (j,s) B)
            (sourceBlockColorAxis (k,t) C)
            (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) :=
  originalPlane_axes_color_sum g j k s t (2 : Fin 3) (1 : Fin 3) ψ

#print axioms originalPlane_axes_color_sum_reversed

end
end FCP.BFSSHPCARTL0B3AIndependent
