import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD8OrbitalPlaneIsometry
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG4JExactGaugeDataAssemblyProbe
import OAI.MathematicalPhysics.BFSS.CovariantFields

/-! The original orbital rotation commutes with the paired bosonic gauge action. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD23
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators

set_option maxRecDepth 4096 in
private theorem gauge_coordinate (g : GaugeGroup 2) (X : Boson 2)
    (k : SpaceIndex) (C : ColorIndex 2) :
    pairedGaugeData.boson g X (k, C) =
      ∑ A : ColorIndex 2, pairedAlgebraData.adjointCoefficient g A C * X (k, A) := by
  have h := congrArg (fun a : ColorVector 2 => a C)
    (pairedGaugeData.spatialColor_boson g X k)
  exact h.trans
    (pairedAlgebraData.colorConjugate_coefficient g (spatialColor X k) C)

set_option maxRecDepth 4096 in
theorem pairedOrbitalGauge_commutes (i : SpaceIndex) (t : ℝ) (g : GaugeGroup 2)
    (X : Boson 2) :
    orbitalPlaneIsometry i t (pairedGaugeData.boson g X) =
      pairedGaugeData.boson g (orbitalPlaneIsometry i t X) := by
  ext p
  rcases p with ⟨k, C⟩
  let O := realSpatialPlaneRotation i t
  let D (A : ColorIndex 2) := pairedAlgebraData.adjointCoefficient g A C
  calc
    _ = ∑ l : SpaceIndex, O l k * (∑ A : ColorIndex 2, D A * X (l, A)) := by
      rw [orbitalPlaneIsometry_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [gauge_coordinate]
    _ = ∑ A : ColorIndex 2, D A * (∑ l : SpaceIndex, O l k * X (l, A)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro l _
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [gauge_coordinate]
      apply Finset.sum_congr rfl
      intro A _
      rw [orbitalPlaneIsometry_apply]

set_option maxRecDepth 4096 in
theorem pairedOrbitalGauge_symm_commutes (i : SpaceIndex) (t : ℝ)
    (g : GaugeGroup 2) (X : Boson 2) :
    (orbitalPlaneIsometry i t).symm (pairedGaugeData.boson g X) =
      pairedGaugeData.boson g ((orbitalPlaneIsometry i t).symm X) := by
  apply (orbitalPlaneIsometry i t).injective
  rw [(orbitalPlaneIsometry i t).apply_symm_apply, pairedOrbitalGauge_commutes,
    (orbitalPlaneIsometry i t).apply_symm_apply]

#print axioms pairedOrbitalGauge_commutes
#print axioms pairedOrbitalGauge_symm_commutes
end
end FCP.BFSSP3AuxHardyG18HBD23
