import diagnostics.Fixed52ExchangeChunks.NativeBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G7KOriginalSourceFlowExactGaugeImplementationProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6H5E8YOriginalSU2ExactSourceEulerFactorizationProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG4JExactGaugeDataAssemblyProbe

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52GaugeBinding
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4B FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6G6K FCP.BFSSSU2PhysicalDomainL6G6X
open FCP.BFSSSU2PhysicalDomainL6G6Z FCP.BFSSSU2PhysicalDomainL6G7K
open FCP.BFSSSU2PhysicalDomainL6H5E8Y FCP.BFSSFixed52NativeBinding

theorem generator_zero_implies_fiber_flow_fixed
    (c : ColorIndex 2) (v : Fermion 2)
    (h : sourceFiberFermionColorGenerator pairedAlgebraData c v = 0)
    (t : ℝ) : sourceFermionColorFlow c t v = v := by
  have hb := sourceFermionColorFlow_initial_bound c t v
  rw [h, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

theorem frozenFiber_two_flows_fixed (t : ℝ) :
    fermionGaugeLinearEquiv (sourcePlusIGaugeCurve (2 : Fin 3) t) frozenFiber = frozenFiber ∧
    fermionGaugeLinearEquiv (sourcePlusIGaugeCurve (1 : Fin 3) t) frozenFiber = frozenFiber := by
  have h2 : sourceFermionColorFlow (2 : Fin 3) t frozenFiber = frozenFiber :=
    generator_zero_implies_fiber_flow_fixed (2 : Fin 3) frozenFiber
      frozenFiber_two_generators_zero.1 t
  have h1 : sourceFermionColorFlow (1 : Fin 3) t frozenFiber = frozenFiber :=
    generator_zero_implies_fiber_flow_fixed (1 : Fin 3) frozenFiber
      frozenFiber_two_generators_zero.2 t
  exact ⟨(sourceFermionColorFlow_eq_actualGauge_apply (2 : Fin 3) t frozenFiber).symm.trans h2,
    (sourceFermionColorFlow_eq_actualGauge_apply (1 : Fin 3) t frozenFiber).symm.trans h1⟩

private theorem gauge_mul_apply (g h : GaugeGroup 2) (v : Fermion 2) :
    fermionGaugeLinearEquiv (g * h) v =
      fermionGaugeLinearEquiv g (fermionGaugeLinearEquiv h v) := by
  have hmul := congrArg (fun T : Fermion 2 ≃ₗ[ℂ] Fermion 2 => T v)
    (map_mul fermionGaugeLinearHom g h)
  exact hmul

theorem frozenFiber_gauge_fixed (g : GaugeGroup 2) :
    fermionGaugeLinearEquiv g frozenFiber = frozenFiber := by
  obtain ⟨a, b, c, habc⟩ := original_source_zyz_exists g
  rw [← habc, gauge_mul_apply, gauge_mul_apply,
    (frozenFiber_two_flows_fixed c).1,
    (frozenFiber_two_flows_fixed b).2,
    (frozenFiber_two_flows_fixed a).1]

theorem frozenFiber_actualGauge_fixed (g : GaugeGroup 2) :
    pairedGaugeData.fermion g frozenFiber = frozenFiber := by
  change fermionGaugeLinearEquiv g frozenFiber = frozenFiber
  exact frozenFiber_gauge_fixed g

theorem frozenFiber_nonzero_actualGauge_fixed :
    frozenFiber ≠ 0 ∧ ∀ g : GaugeGroup 2, pairedGaugeData.fermion g frozenFiber = frozenFiber :=
  ⟨frozenFiber_nonzero, frozenFiber_actualGauge_fixed⟩

#print axioms generator_zero_implies_fiber_flow_fixed
#print axioms frozenFiber_two_flows_fixed
#print axioms frozenFiber_gauge_fixed
#print axioms frozenFiber_actualGauge_fixed
#print axioms frozenFiber_nonzero_actualGauge_fixed

end
end FCP.BFSSFixed52GaugeBinding
