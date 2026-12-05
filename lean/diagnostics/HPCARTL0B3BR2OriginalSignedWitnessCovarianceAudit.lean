import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3BR2OriginalSignedWitnessCovariance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0B3BR2Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSHPCARTL0B3AR3
open FCP.BFSSHPCARTL0B3BR2

theorem signedWitness_normalization (j k : Fin 8) (s t : Fin 2)
    (a : ColorIndex 2) :
    sourceSignedWitness j k s t a =
      (1 / 4 : ℂ) •
        (orderedWitness j k s t a + orderedWitness k j t s a) := rfl

#print axioms signedWitness_normalization

theorem signedWitness_color_two_covariant
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (sourceSignedWitness j k s t (2 : Fin 3) ψ) =
      ∑ A : ColorIndex 2, colorCoeff g A (2 : Fin 3) •
        sourceSignedWitness j k s t A
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) :=
  originalSignedWitness_covariant g j k s t (2 : Fin 3) ψ

#print axioms signedWitness_color_two_covariant

end
end FCP.BFSSHPCARTL0B3BR2Independent
