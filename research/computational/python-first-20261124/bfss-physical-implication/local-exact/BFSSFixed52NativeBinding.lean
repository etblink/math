import diagnostics.Fixed52ExchangeChunks.GlobalConsumer
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedColor

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52NativeBinding
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSFixed52 FCP.BFSSMSYPackedColor FCP.BFSSMSYPackedCarrier
open FCP.BFSSSU2GaugeG1A FCP.BFSSIBIG1BOriginalSignedCross
open FCP.BFSSSU2PhysicalDomainL6G6K

def frozenPacked : PackedCoordinates :=
  integerPacked (fun t => seedCoefficient t.val)

def frozenFiber : Fermion 2 := packedCarrier frozenPacked

theorem frozenPacked_nonzero : frozenPacked ≠ 0 := by
  intro h
  have hc := congrArg (fun v : PackedCoordinates => v (41600 : Fin (2 ^ 24))) h
  change integerPacked (fun t => seedCoefficient t.val) (41600 : Fin (2 ^ 24)) = (0 : ℂ) at hc
  rw [integerPacked_at] at hc
  change (seedCoefficient 41600 : ℂ) = 0 at hc
  rw [fixedSeed_occupationAnchor] at hc
  norm_num at hc

theorem frozenFiber_nonzero : frozenFiber ≠ 0 := by
  intro h
  apply frozenPacked_nonzero
  apply packedCarrier.injective
  rw [map_zero]
  exact h

theorem frozenFiber_two_generators_zero :
    sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) frozenFiber = 0 ∧
    sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) frozenFiber = 0 := by
  have h : packedColorPlane (0 : Fin 3) (1 : Fin 3) frozenPacked = 0 ∧
      packedColorPlane (0 : Fin 3) (2 : Fin 3) frozenPacked = 0 :=
    FCP.BFSSFixed52ExchangeChunks.GlobalConsumer.literal_two_planes_zero
  constructor
  · rw [frozenFiber, packed_plane01_generator, h.1, map_zero, smul_zero]
  · rw [frozenFiber, packed_plane02_generator, h.2, map_zero, smul_zero]

theorem frozenFiber_nonzero_two_generators :
    frozenFiber ≠ 0 ∧
    sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) frozenFiber = 0 ∧
    sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) frozenFiber = 0 :=
  ⟨frozenFiber_nonzero, frozenFiber_two_generators_zero⟩

#print axioms frozenPacked_nonzero
#print axioms frozenFiber_nonzero
#print axioms frozenFiber_two_generators_zero
#print axioms frozenFiber_nonzero_two_generators

end
end FCP.BFSSFixed52NativeBinding
