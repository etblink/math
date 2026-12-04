import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3AR3OriginalPlaneColorSum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0B3AR3Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0B3AR3

theorem sourcePlane_source (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) :
    sourcePlane j k s t b c =
      originalPlaneWitness (sourceBlockColorAxis (j,s) b)
        (sourceBlockColorAxis (k,t) c) := rfl

#print axioms sourcePlane_source

/-- Independent exact coefficient crosswalk on the original color carrier. -/
theorem sourceRealCoeff_source (g : GaugeGroup 2) (B b : ColorIndex 2) :
    sourceRealCoeff g B b =
      FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B b := rfl

#print axioms sourceRealCoeff_source

/-- Independent reversed ordered plane. -/
theorem originalPlane_axes_color_sum_reversed
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (sourcePlane j k s t (2 : Fin 3) (1 : Fin 3) ψ) =
    ∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
      ((sourceRealCoeff g B (2 : Fin 3) : ℂ) *
        (sourceRealCoeff g C (1 : Fin 3) : ℂ)) •
        sourcePlane j k s t B C
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) :=
  originalPlane_axes_color_sum g j k s t (2 : Fin 3) (1 : Fin 3) ψ

#print axioms originalPlane_axes_color_sum_reversed

end
end FCP.BFSSHPCARTL0B3AR3Independent
