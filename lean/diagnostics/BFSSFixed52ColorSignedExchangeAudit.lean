import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSignedExchange

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

/-- Literal source consumer with both premises exposed. -/
theorem literal_plane02_of_signed_exchange
    (hs : ∀ m : Occupation, seedCoefficient (exchangeMask m).val =
      exchangeSign m * seedCoefficient m.val)
    (hz : packedColorPlane (0 : Fin 3) (1 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) = 0) :
    packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) = 0 := by
  apply PiLp.ext
  intro m
  change packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) m = 0
  refine packedPlane02_zero_of_signed_exchange (fun t => seedCoefficient t.val) hs ?_ m
  intro t
  have h := congrArg (fun x : FCP.BFSSMSYPackedCarrier.PackedCoordinates => x t) hz
  exact h

#print axioms literal_plane02_of_signed_exchange

end FCP.BFSSFixed52Independent
