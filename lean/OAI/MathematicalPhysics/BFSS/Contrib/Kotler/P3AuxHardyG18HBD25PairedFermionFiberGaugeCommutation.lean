import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD24PairedFermionGeneratorGaugeCommutation

/-! The original finite fermionic plane action commutes with the paired gauge action. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD25
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD24

attribute [local irreducible] planeK

set_option maxRecDepth 4096 in
theorem pairedPlaneFiber_gauge_commutes (i : SpaceIndex) (t : ℝ)
    (g : GaugeGroup 2) (v : Fermion 2) :
    pairedGaugeData.fermion g (planeFiber pairedAlgebraData i t v) =
      planeFiber pairedAlgebraData i t (pairedGaugeData.fermion g v) := by
  let G : Op := (pairedGaugeData.fermion g).toContinuousLinearEquiv.toContinuousLinearMap
  let K : Op := planeK pairedAlgebraData i
  have hGK : Commute G K := by
    change G * K = K * G
    apply ContinuousLinearMap.ext
    intro w
    exact pairedPlaneK_gauge_commutes i g w
  have hExp : Commute G (NormedSpace.exp ((t : ℂ) • K)) :=
    (hGK.smul_right (t : ℂ)).exp_right
  simp only [planeFiber_apply]
  exact congrArg (fun T : Op => T v) hExp.eq

set_option maxRecDepth 4096 in
theorem pairedPlaneFiber_symm_gauge_commutes (i : SpaceIndex) (t : ℝ)
    (g : GaugeGroup 2) (v : Fermion 2) :
    pairedGaugeData.fermion g ((planeFiber pairedAlgebraData i t).symm v) =
      (planeFiber pairedAlgebraData i t).symm (pairedGaugeData.fermion g v) := by
  let U := planeFiber pairedAlgebraData i t
  apply U.injective
  calc
    U (pairedGaugeData.fermion g (U.symm v)) =
        pairedGaugeData.fermion g (U (U.symm v)) :=
      (pairedPlaneFiber_gauge_commutes i t g (U.symm v)).symm
    _ = pairedGaugeData.fermion g v :=
      congrArg (fun w : Fermion 2 => pairedGaugeData.fermion g w) (U.apply_symm_apply v)
    _ = U (U.symm (pairedGaugeData.fermion g v)) := (U.apply_symm_apply _).symm

#print axioms pairedPlaneFiber_gauge_commutes
#print axioms pairedPlaneFiber_symm_gauge_commutes
end
end FCP.BFSSP3AuxHardyG18HBD25
