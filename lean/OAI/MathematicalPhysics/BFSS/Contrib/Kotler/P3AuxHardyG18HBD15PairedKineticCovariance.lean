import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD14KineticEntriesAndOperator

/-! Covariance of the complete kinetic summand of the original smooth supercharge. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD15
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD14
open scoped BigOperators

/-- The kinetic summand of the source charge, with its original factor and index order. -/
private def sourceKinetic {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    SmoothCore N →ₗ[ℂ] SmoothCore N :=
  ∑ k : SpaceIndex, ∑ C : ColorIndex N, ∑ b : SpinIndex,
    (-Complex.I * (M.gamma k α b : ℂ)) •
      ((M.fermionAction b C).comp (AlgebraData.coordinateDerivative (N := N) k C))

/-- The potential summand of the source charge. -/
private def sourcePotential {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    SmoothCore N →ₗ[ℂ] SmoothCore N :=
  ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ A : ColorIndex N,
    ∑ B : ColorIndex N, ∑ C : ColorIndex N, ∑ b : SpinIndex,
      (((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo k l α b : ℝ) : ℂ) •
        ((M.fermionAction b A).comp
          ((AlgebraData.position (N := N) k B).comp (AlgebraData.position (N := N) l C)))

private theorem source_charge_eq_kinetic_add {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    M.charge α = sourceKinetic M α + sourcePotential M α :=
  rfl

/-- The kinetic summand of the original paired charge. -/
def pairedKinetic (α : SpinIndex) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  sourceKinetic pairedAlgebraData α

/-- The potential summand of the original paired charge. -/
def pairedPotential (α : SpinIndex) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  sourcePotential pairedAlgebraData α

theorem paired_charge_eq_kinetic_add (α : SpinIndex) :
    pairedAlgebraData.charge α = pairedKinetic α + pairedPotential α :=
  source_charge_eq_kinetic_add pairedAlgebraData α

theorem refold_weighted_sum {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℂ E] (r : A → ℂ) (c : A → B → ℂ) (x : B → E) :
    (∑ a : A, r a • (∑ b : B, c a b • x b)) =
      ∑ b : B, (∑ a : A, r a * c a b) • x b := by
  calc
    _ = ∑ a : A, ∑ b : B, (r a * c a b) • x b := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ b : B, ∑ a : A, (r a * c a b) • x b := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_smul]

private def kineticColor (C : ColorIndex 2) (α : SpinIndex) (f : SmoothCore 2) :
    SmoothCore 2 :=
  ∑ k : SpaceIndex, ∑ b : SpinIndex, (-Complex.I * (pairedAlgebraData.gamma k α b : ℂ)) •
    pairedAlgebraData.fermionAction b C (AlgebraData.coordinateDerivative (N := 2) k C f)

set_option maxRecDepth 4096 in
private theorem pairedKinetic_apply (α : SpinIndex) (f : SmoothCore 2) :
    pairedKinetic α f = ∑ C : ColorIndex 2, kineticColor C α f := by
  let ev : (SmoothCore 2 →ₗ[ℂ] SmoothCore 2) →ₗ[ℂ] SmoothCore 2 :=
    { toFun := fun L => L f
      map_add' := fun L T => rfl
      map_smul' := fun c L => rfl }
  let term (k : SpaceIndex) (C : ColorIndex 2) (b : SpinIndex) : SmoothCore 2 :=
    (-Complex.I * (pairedAlgebraData.gamma k α b : ℂ)) •
      pairedAlgebraData.fermionAction b C (AlgebraData.coordinateDerivative (N := 2) k C f)
  change ev (pairedKinetic α) = _
  unfold pairedKinetic sourceKinetic
  simp only [map_sum ev, map_smul ev]
  change (∑ k : SpaceIndex, ∑ C : ColorIndex 2, ∑ b : SpinIndex, term k C b) =
    ∑ C : ColorIndex 2, ∑ k : SpaceIndex, ∑ b : SpinIndex, term k C b
  exact Finset.sum_comm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem kinetic_color_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (C : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (kineticColor C α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        kineticColor C ν (pairedPlaneCoreAction i t f) := by
  let W := pairedPlaneCoreAction i t
  let O (l k : SpaceIndex) : ℂ := realSpatialPlaneRotation i t l k
  let S (a b : SpinIndex) : ℂ := realSpinPlaneRotation pairedAlgebraData i t a b
  let G (k : SpaceIndex) (a b : SpinIndex) : ℂ := pairedAlgebraData.gamma k a b
  let X (v : SpinIndex × SpaceIndex) : SmoothCore 2 :=
    pairedAlgebraData.fermionAction v.1 C (AlgebraData.coordinateDerivative (N := 2) v.2 C (W f))
  have hcoeff (a : SpinIndex) (l : SpaceIndex) :
      (∑ k : SpaceIndex, ∑ b : SpinIndex, (-Complex.I * G k α b) * (S a b * O l k)) =
        ∑ ν : SpinIndex, S ν α * (-Complex.I * G l ν a) := by
    calc
      _ = (-Complex.I) * (∑ k : SpaceIndex, ∑ b : SpinIndex, O l k * (G k α b * S a b)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (-Complex.I) * (∑ ν : SpinIndex, S ν α * G l ν a) :=
        congrArg (fun c : ℂ => (-Complex.I) * c)
          (kinetic_gamma_entry pairedAlgebraData i hi t l α a).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ν _
        ring
  change W (∑ k : SpaceIndex, ∑ b : SpinIndex, (-Complex.I * G k α b) •
      pairedAlgebraData.fermionAction b C (AlgebraData.coordinateDerivative (N := 2) k C f)) =
    ∑ ν : SpinIndex, S ν α • (∑ l : SpaceIndex, ∑ a : SpinIndex, (-Complex.I * G l ν a) • X (a, l))
  calc
    _ = ∑ k : SpaceIndex, ∑ b : SpinIndex, (-Complex.I * G k α b) •
        (∑ a : SpinIndex, ∑ l : SpaceIndex, (S a b * O l k) • X (a, l)) := by
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro b _
      exact congrArg (fun y : SmoothCore 2 => (-Complex.I * G k α b) • y)
        (paired_kinetic_operator_intertwining i t b k C f)
    _ = ∑ a : SpinIndex, ∑ l : SpaceIndex,
        (∑ k : SpaceIndex, ∑ b : SpinIndex, (-Complex.I * G k α b) * (S a b * O l k)) • X (a, l) := by
      simpa only [Fintype.sum_prod_type] using refold_weighted_sum
        (fun u : SpaceIndex × SpinIndex => -Complex.I * G u.1 α u.2)
        (fun (u : SpaceIndex × SpinIndex) (v : SpinIndex × SpaceIndex) => S v.1 u.2 * O v.2 u.1) X
    _ = ∑ a : SpinIndex, ∑ l : SpaceIndex,
        (∑ ν : SpinIndex, S ν α * (-Complex.I * G l ν a)) • X (a, l) := by
      simp only [hcoeff]
    _ = ∑ ν : SpinIndex, S ν α • (∑ a : SpinIndex, ∑ l : SpaceIndex, (-Complex.I * G l ν a) • X (a, l)) := by
      symm
      simpa only [Fintype.sum_prod_type] using refold_weighted_sum
        (fun ν : SpinIndex => S ν α)
        (fun (ν : SpinIndex) (v : SpinIndex × SpaceIndex) => -Complex.I * G v.2 ν v.1) X
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ν _
      exact congrArg (fun y : SmoothCore 2 => S ν α • y) Finset.sum_comm

set_option maxRecDepth 4096 in
theorem pairedKinetic_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (pairedKinetic α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        pairedKinetic ν (pairedPlaneCoreAction i t f) := by
  simp only [pairedKinetic_apply, map_sum, Finset.smul_sum]
  calc
    _ = ∑ C : ColorIndex 2, ∑ ν : SpinIndex,
        (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
          kineticColor C ν (pairedPlaneCoreAction i t f) :=
      Finset.sum_congr rfl fun C _ => kinetic_color_covariance i hi t α C f
    _ = _ := Finset.sum_comm

#print axioms paired_charge_eq_kinetic_add
#print axioms pairedKinetic_covariance
end
end FCP.BFSSP3AuxHardyG18HBD15
