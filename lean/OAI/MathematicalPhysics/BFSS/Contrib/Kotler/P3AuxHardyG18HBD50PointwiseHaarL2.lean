import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD49PointwiseHaarAverage
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Identify the pointwise Haar average with its original spin-column average in full L². -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD50
noncomputable section
open MeasureTheory Set OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_ae)
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD48
open FCP.BFSSP3AuxHardyG18HBD49
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace

attribute [local instance] pairedRotationAmbient_topologicalGroup pairedCompactRotationGroup_compact

theorem pairedSmoothColumnOrbit_coreToL2_integrable (η : SpinIndex → SmoothCore 2)
    (a : SpinIndex) :
    Integrable (fun g => coreToL2 (pairedSmoothColumnOrbit η g a)) pairedRotationHaar := by
  have hcont : Continuous (fun g : PairedRotationGroup => coreToL2 (pairedSmoothColumnOrbit η g a)) := by
    have hs : Continuous pairedRotationSpinMatrix :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hspin : Continuous (fun g : PairedRotationGroup => pairedRotationSpinMatrix (g : RotationAmbient)) :=
      hs.comp continuous_subtype_val
    simp only [pairedSmoothColumnOrbit, map_sum, map_smul, pairedAmbientCoreAction_coreToL2]
    refine continuous_finsetSum Finset.univ fun b _ => ?_
    have hentry : Continuous (fun g : PairedRotationGroup =>
        pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) :=
      (continuous_apply a).comp ((continuous_apply b).comp (hspin.comp continuous_inv))
    have hvector : Continuous (fun g : PairedRotationGroup =>
        pairedRotationL2 (g : RotationAmbient) (coreToL2 (η b))) :=
      (pairedRotationL2_strongContinuous (coreToL2 (η b))).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp hentry).smul hvector
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

#print axioms pairedSmoothColumnOrbit_coreToL2_integrable

set_option maxHeartbeats 600000 in
theorem pairedSpinColumnAverage_ae_eq_pointwise (η : SpinIndex → SmoothCore 2)
    (R : ℝ) (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → η b X = 0)
    (a : SpinIndex) :
    (pairedSpinColumnAverage (fun b => coreToL2 (η b)) a : Boson 2 → Fermion 2)
      =ᵐ[volume] pairedPointwiseColumnAverage η a := by
  let orbit : PairedRotationGroup → Boson 2 → Fermion 2 :=
    fun g X => pairedSmoothColumnOrbit η g a X
  let v : PairedRotationGroup → FullL2 2 :=
    fun g => coreToL2 (pairedSmoothColumnOrbit η g a)
  let u : FullL2 2 := ∫ g, v g ∂pairedRotationHaar
  have hv : Integrable v pairedRotationHaar := pairedSmoothColumnOrbit_coreToL2_integrable η a
  have hcont : Continuous (Function.uncurry orbit) := pairedSmoothColumnOrbit_jointContinuous η a
  have hcompact : HasCompactSupport (Function.uncurry orbit) := by
    have hsubset : tsupport (Function.uncurry orbit) ⊆
        (Set.univ : Set PairedRotationGroup) ×ˢ Metric.closedBall (0 : Boson 2) R := by
      apply closure_minimal _ (isClosed_univ.prod Metric.isClosed_closedBall)
      intro q hq
      refine ⟨Set.mem_univ q.1, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun h => hq (pairedSmoothColumnOrbit_eq_zero_outside η R hη q.1 a q.2 h)
    exact (isCompact_univ.prod (isCompact_closedBall (0 : Boson 2) R)).of_isClosed_subset
      isClosed_closure hsubset
  have hProd (s : Set (Boson 2)) :
      Integrable (Function.uncurry orbit) (pairedRotationHaar.prod (volume.restrict s)) :=
    hcont.integrable_of_hasCompactSupport hcompact
  have hu : pairedSpinColumnAverage (fun b => coreToL2 (η b)) a = u :=
    pairedSpinColumnAverage_eq_integral_coreToL2 η a
  rw [hu]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hs
    exact integrableOn_Lp_of_measure_ne_top u fact_one_le_two_ennreal.elim hs.ne
  · intro s _ _
    change Integrable (fun X => ∫ g, orbit g X ∂pairedRotationHaar) (volume.restrict s)
    exact (hProd s).integral_prod_right
  · intro s hs hfin
    let lhs : Fermion 2 := ∫ X in s, u X ∂volume
    let rhs : Fermion 2 := ∫ X in s, pairedPointwiseColumnAverage η a X ∂volume
    change lhs = rhs
    have hswap : (∫ g, (∫ X in s, orbit g X ∂volume) ∂pairedRotationHaar) = rhs :=
      integral_integral_swap (f := orbit) (hProd s)
    have hslice : Integrable (fun g => ∫ X in s, orbit g X ∂volume) pairedRotationHaar :=
      (hProd s).integral_prod_left
    have hpair (c : Fermion 2) : ⟪c, lhs⟫_ℂ = ⟪c, rhs⟫_ℂ := by
      let w : FullL2 2 := indicatorConstLp 2 hs hfin.ne c
      calc
        _ = ⟪w, u⟫_ℂ :=
          (L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs hfin.ne c u).symm
        _ = ∫ g, ⟪w, v g⟫_ℂ ∂pairedRotationHaar :=
          (integral_inner hv w).symm
        _ = ∫ g, ⟪c, ∫ X in s, orbit g X ∂volume⟫_ℂ ∂pairedRotationHaar := by
          apply integral_congr_ae
          filter_upwards with g
          calc
            _ = ⟪c, ∫ X in s, v g X ∂volume⟫_ℂ :=
              L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs hfin.ne c (v g)
            _ = _ := congrArg (inner ℂ c) (integral_congr_ae
              (ae_restrict_of_ae (coreToL2_ae (pairedSmoothColumnOrbit η g a))))
        _ = ⟪c, ∫ g, (∫ X in s, orbit g X ∂volume) ∂pairedRotationHaar⟫_ℂ :=
          integral_inner hslice c
        _ = _ := congrArg (inner ℂ c) hswap
    have hz : ⟪lhs - rhs, lhs - rhs⟫_ℂ = 0 := by
      rw [inner_sub_right, hpair (lhs - rhs), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

#print axioms pairedSpinColumnAverage_ae_eq_pointwise

end
end FCP.BFSSP3AuxHardyG18HBD50
