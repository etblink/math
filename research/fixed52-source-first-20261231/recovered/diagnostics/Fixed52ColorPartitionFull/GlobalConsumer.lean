import diagnostics.Fixed52ColorPartitionFull.GlobalAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ColorPartitionFull.GlobalConsumer
open FCP.BFSSFixed52 FCP.BFSSMSYPackedColor OAI.BFSSQuantum

theorem literal_plane01_vector_zero :
    packedColorPlane (0 : Fin 3) (1 : Fin 3)
      (integerPacked (fun t => seedCoefficient t.val)) = 0 := by
  apply PiLp.ext
  intro m
  change (packedColorPlane (0 : Fin 3) (1 : Fin 3)
    (integerPacked (fun t => seedCoefficient t.val))) m = 0
  exact FCP.BFSSFixed52ColorPartitionFull.GlobalAssembly.literal_plane01_zero m

#print axioms literal_plane01_vector_zero

end FCP.BFSSFixed52ColorPartitionFull.GlobalConsumer
