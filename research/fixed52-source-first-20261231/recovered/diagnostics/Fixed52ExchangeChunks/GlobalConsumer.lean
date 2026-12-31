import diagnostics.Fixed52ExchangeChunks.GlobalExchange
import diagnostics.Fixed52ColorPartitionFull.GlobalConsumer
import diagnostics.BFSSFixed52ColorSignedExchangeAudit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.GlobalConsumer
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

theorem literal_plane02_vector_zero : packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) = 0 :=
  FCP.BFSSFixed52Independent.literal_plane02_of_signed_exchange FCP.BFSSFixed52ExchangeChunks.GlobalExchange.frozen_signed_exchange FCP.BFSSFixed52ColorPartitionFull.GlobalConsumer.literal_plane01_vector_zero

#print axioms literal_plane02_vector_zero

theorem literal_two_planes_zero : packedColorPlane (0 : Fin 3) (1 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) = 0 ∧ packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) = 0 :=
  ⟨FCP.BFSSFixed52ColorPartitionFull.GlobalConsumer.literal_plane01_vector_zero, literal_plane02_vector_zero⟩

#print axioms literal_two_planes_zero

end FCP.BFSSFixed52ExchangeChunks.GlobalConsumer
