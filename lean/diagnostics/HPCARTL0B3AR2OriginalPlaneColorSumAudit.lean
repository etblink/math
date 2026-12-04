import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3AR2OriginalPlaneColorSum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0B3AR2Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0B3AR2

/-- Verify that the typed interface is the literal prior plane,
not a newly selected representation. -/
theorem originalColorPlane_source (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) :
    originalColorPlane j k s t b c =
      originalPlaneWitness (sourceBlockColorAxis (j,s) b)
        (sourceBlockColorAxis (k,t) c) := rfl

#print axioms originalColorPlane_source

/-- Explicit reversed ordered colors, using the source-exact interface. -/
theorem originalPlane_axes_color_sum_reversed
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (originalColorPlane j k s t 2 1 ψ) =
    ∑ B : Fin 3, ∑ C : Fin 3,
      (originalColorCoeff g B 2 * originalColorCoeff g C 1) •
        originalColorPlane j k s t B C
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) :=
  originalPlane_axes_color_sum g j k s t 2 1 ψ

#print axioms originalPlane_axes_color_sum_reversed

end
end FCP.BFSSHPCARTL0B3AR2Independent
