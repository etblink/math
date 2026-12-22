import diagnostics.BFSSFixed52ExponentialFixed
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD62RotationFactorDerivatives
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G7KOriginalSourceFlowExactGaugeImplementationProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6H5E8YOriginalSU2ExactSourceEulerFactorizationProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG4JExactGaugeDataAssemblyProbe

/-! QUALIFICATION CANDIDATE. Group form of the native invariance conditions, for any vector of `Fermion 2`.

`GroupInv v`: fixed by every element of the actual gauge action `pairedGaugeData.fermion` and by every plane unitary
`planeUnitary pairedAlgebraData i t` (`i ≠ 8`, `t : ℝ`). `LieInv v`: annihilated by the star-plane generators
`planeK pairedAlgebraData i` (`i ≠ 8`) and the colour generators `1, 2`. `groupInv_iff_lieInv` proves they agree.

Reuse: AK `planeUnitary_fixed_of_annihilation`; HBD62 `planeUnitary_hasDerivAt_zero`; G6Z
`sourceFermionColorFlow_initial_bound`, `sourceFermionColorFlow_derivative_zero`; G7K
`sourceFermionColorFlow_eq_actualGauge_apply`; H5E8Y `original_source_zyz_exists` (colours 2, 1, 2). `flow_fixed`
and `gauge_fixed_of_colour` are BD's proofs for an arbitrary vector. -/
set_option autoImplicit false

namespace FCP.NativeGroupForm
noncomputable section

open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSU2PhysicalDomainL6G6K FCP.BFSSSU2PhysicalDomainL6G6Z FCP.BFSSSU2PhysicalDomainL6G7K
open FCP.BFSSSU2PhysicalDomainL6H5E8Y FCP.BFSSSU2GaugeG4B FCP.BFSSSU2GaugeG4J FCP.BFSSSU2PhysicalDomainL6G6X
open FCP.BFSSFixed52Exponential FCP.BFSSP3AuxHardyG18HBD62

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

def GroupInv (v : Fermion 2) : Prop :=
  (∀ g : GaugeGroup 2, pairedGaugeData.fermion g v = v) ∧
  ∀ i : SpaceIndex, i ≠ 8 → ∀ t : ℝ, (planeUnitary pairedAlgebraData i t : Op) v = v

def LieInv (v : Fermion 2) : Prop :=
  (∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i v = 0) ∧
  sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) v = 0 ∧
  sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) v = 0

theorem flow_fixed (c : ColorIndex 2) (v : Fermion 2)
    (h : sourceFiberFermionColorGenerator pairedAlgebraData c v = 0) (t : ℝ) :
    sourceFermionColorFlow c t v = v := by
  have hb := sourceFermionColorFlow_initial_bound c t v
  rw [h, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

theorem gauge_mul_apply (g h : GaugeGroup 2) (v : Fermion 2) :
    fermionGaugeLinearEquiv (g * h) v = fermionGaugeLinearEquiv g (fermionGaugeLinearEquiv h v) :=
  congrArg (fun T : Fermion 2 ≃ₗ[ℂ] Fermion 2 => T v) (map_mul fermionGaugeLinearHom g h)

theorem deriv_const_zero {f : ℝ → Fermion 2} {v d : Fermion 2} (hf : ∀ t, f t = v)
    (hd : HasDerivAt f d 0) : d = 0 := by
  have hc : HasDerivAt f 0 0 := by
    rw [show f = fun _ => v from funext hf]
    exact hasDerivAt_const 0 v
  exact hd.unique hc

theorem colour_zero_of_gauge (v : Fermion 2) (hg : ∀ g : GaugeGroup 2, pairedGaugeData.fermion g v = v)
    (c : ColorIndex 2) : sourceFiberFermionColorGenerator pairedAlgebraData c v = 0 := by
  have hf : ∀ t : ℝ, sourceFermionColorFlow c t v = v := by
    intro t
    rw [sourceFermionColorFlow_eq_actualGauge_apply]
    exact hg (sourcePlusIGaugeCurve c t)
  exact deriv_const_zero hf (sourceFermionColorFlow_derivative_zero c v)

theorem plane_zero_of_fixed (v : Fermion 2) (i : SpaceIndex)
    (hp : ∀ t : ℝ, (planeUnitary pairedAlgebraData i t : Op) v = v) : planeK pairedAlgebraData i v = 0 := by
  have hd : HasDerivAt (fun t : ℝ => (planeUnitary pairedAlgebraData i t : Op) v)
      (planeK pairedAlgebraData i v) 0 :=
    ((ContinuousLinearMap.apply ℂ (Fermion 2) v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (planeUnitary_hasDerivAt_zero pairedAlgebraData i)
  exact deriv_const_zero hp hd

theorem gauge_fixed_of_colour (v : Fermion 2)
    (h1 : sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) v = 0)
    (h2 : sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) v = 0) (g : GaugeGroup 2) :
    pairedGaugeData.fermion g v = v := by
  have hflow : ∀ (c : ColorIndex 2), sourceFiberFermionColorGenerator pairedAlgebraData c v = 0 →
      ∀ t : ℝ, fermionGaugeLinearEquiv (sourcePlusIGaugeCurve c t) v = v := fun c hc t =>
    (sourceFermionColorFlow_eq_actualGauge_apply c t v).symm.trans (flow_fixed c v hc t)
  change fermionGaugeLinearEquiv g v = v
  obtain ⟨a, b, c, habc⟩ := original_source_zyz_exists g
  rw [← habc, gauge_mul_apply, gauge_mul_apply, hflow (2 : Fin 3) h2 c, hflow (1 : Fin 3) h1 b, hflow (2 : Fin 3) h2 a]

theorem groupInv_iff_lieInv (v : Fermion 2) : GroupInv v ↔ LieInv v := by
  constructor
  · rintro ⟨hg, hp⟩
    exact ⟨fun i hi => plane_zero_of_fixed v i (hp i hi), colour_zero_of_gauge v hg (1 : Fin 3),
      colour_zero_of_gauge v hg (2 : Fin 3)⟩
  · rintro ⟨hs, h1, h2⟩
    exact ⟨gauge_fixed_of_colour v h1 h2,
      fun i hi t => planeUnitary_fixed_of_annihilation pairedAlgebraData i t v (hs i hi)⟩

#print axioms groupInv_iff_lieInv

end
end FCP.NativeGroupForm
