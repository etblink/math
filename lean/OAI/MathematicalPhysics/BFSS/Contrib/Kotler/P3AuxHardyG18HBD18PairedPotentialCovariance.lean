import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD15PairedKineticCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD17PotentialEntriesAndOperator

/-! Covariance of the complete potential summand of the original smooth supercharge. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD18
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD15
open scoped BigOperators
open FCP.BFSSP3AuxHardyG18HBD17

/-- The literal second sum in `AlgebraData.charge`, with the original factor and order. -/
def literalPotential {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    SmoothCore N →ₗ[ℂ] SmoothCore N :=
  ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ A : ColorIndex N,
    ∑ B : ColorIndex N, ∑ C : ColorIndex N, ∑ b : SpinIndex,
      (((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo k l α b : ℝ) : ℂ) •
        ((M.fermionAction b A).comp
          ((AlgebraData.position (N := N) k B).comp (AlgebraData.position (N := N) l C)))

private theorem charge_eq_kinetic_add_literal {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    M.charge α = sourceKinetic M α + literalPotential M α :=
  rfl

set_option maxRecDepth 4096 in
/-- Identify the qualified paired summand without unfolding it on the concrete Fock carrier. -/
theorem pairedPotential_eq_literalPotential (α : SpinIndex) :
    pairedPotential α = literalPotential pairedAlgebraData α := by
  have h : pairedKinetic α + pairedPotential α =
      pairedKinetic α + literalPotential pairedAlgebraData α := by
    calc
      _ = pairedAlgebraData.charge α := (paired_charge_eq_kinetic_add α).symm
      _ = _ := charge_eq_kinetic_add_literal pairedAlgebraData α
  exact add_left_cancel h

private abbrev ColorTriple := ColorIndex 2 × ColorIndex 2 × ColorIndex 2

private def potentialColor (c : ColorTriple) (α : SpinIndex) (f : SmoothCore 2) :
    SmoothCore 2 :=
  ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex,
    (((1 / 2 : ℝ) * pairedAlgebraData.structureConstant c.1 c.2.1 c.2.2 *
      pairedAlgebraData.gammaTwo k l α b : ℝ) : ℂ) •
      pairedAlgebraData.fermionAction b c.1
        (AlgebraData.position (N := 2) k c.2.1 (AlgebraData.position (N := 2) l c.2.2 f))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem pairedPotential_apply (α : SpinIndex) (f : SmoothCore 2) :
    pairedPotential α f = ∑ c : ColorTriple, potentialColor c α f := by
  let ev : (SmoothCore 2 →ₗ[ℂ] SmoothCore 2) →ₗ[ℂ] SmoothCore 2 :=
    { toFun := fun L => L f
      map_add' := fun L T => rfl
      map_smul' := fun z L => rfl }
  let term (k l : SpaceIndex) (c : ColorTriple) (b : SpinIndex) : SmoothCore 2 :=
    (((1 / 2 : ℝ) * pairedAlgebraData.structureConstant c.1 c.2.1 c.2.2 *
      pairedAlgebraData.gammaTwo k l α b : ℝ) : ℂ) •
      pairedAlgebraData.fermionAction b c.1
        (AlgebraData.position (N := 2) k c.2.1 (AlgebraData.position (N := 2) l c.2.2 f))
  rw [pairedPotential_eq_literalPotential]
  change ev (literalPotential pairedAlgebraData α) = _
  unfold literalPotential
  simp only [map_sum ev, map_smul ev]
  change (∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ A : ColorIndex 2, ∑ B : ColorIndex 2,
    ∑ C : ColorIndex 2, ∑ b : SpinIndex, term k l (A, B, C) b) =
      ∑ c : ColorTriple, ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex, term k l c b
  calc
    _ = ∑ u : SpaceIndex × SpaceIndex, ∑ c : ColorTriple, ∑ b : SpinIndex,
        term u.1 u.2 c b := by simp only [Fintype.sum_prod_type]
    _ = ∑ c : ColorTriple, ∑ u : SpaceIndex × SpaceIndex, ∑ b : SpinIndex,
        term u.1 u.2 c b := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem potential_color_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (c : ColorTriple) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (potentialColor c α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        potentialColor c ν (pairedPlaneCoreAction i t f) := by
  let W := pairedPlaneCoreAction i t
  let O (p k : SpaceIndex) : ℂ := realSpatialPlaneRotation i t p k
  let S (a b : SpinIndex) : ℂ := realSpinPlaneRotation pairedAlgebraData i t a b
  let G (k l : SpaceIndex) (a b : SpinIndex) : ℂ := pairedAlgebraData.gammaTwo k l a b
  let d : ℂ := (↑(1 / 2 : ℝ) : ℂ) * (↑(pairedAlgebraData.structureConstant c.1 c.2.1 c.2.2) : ℂ)
  let X (v : SpinIndex × SpaceIndex × SpaceIndex) : SmoothCore 2 :=
    pairedAlgebraData.fermionAction v.1 c.1
      (AlgebraData.position (N := 2) v.2.1 c.2.1 (AlgebraData.position (N := 2) v.2.2 c.2.2 (W f)))
  have hcoeff (a : SpinIndex) (p q : SpaceIndex) :
      (∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex,
        (d * G k l α b) * (S a b * (O p k * O q l))) =
        ∑ ν : SpinIndex, S ν α * (d * G p q ν a) := by
    calc
      _ = d * (∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex,
          (O p k * O q l) * (G k l α b * S a b)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = d * (∑ ν : SpinIndex, S ν α * G p q ν a) :=
        congrArg (fun z : ℂ => d * z) (potential_gammaTwo_entry pairedAlgebraData i hi t p q α a).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ν _
        ring
  simp only [potentialColor, Complex.ofReal_mul]
  change W (∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex, (d * G k l α b) •
      pairedAlgebraData.fermionAction b c.1
        (AlgebraData.position (N := 2) k c.2.1 (AlgebraData.position (N := 2) l c.2.2 f))) =
    ∑ ν : SpinIndex, S ν α •
      (∑ p : SpaceIndex, ∑ q : SpaceIndex, ∑ a : SpinIndex, (d * G p q ν a) • X (a, p, q))
  calc
    _ = ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex, (d * G k l α b) •
        (∑ a : SpinIndex, ∑ p : SpaceIndex, ∑ q : SpaceIndex, (S a b * (O p k * O q l)) • X (a, p, q)) := by
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro b _
      exact congrArg (fun y : SmoothCore 2 => (d * G k l α b) • y)
        (paired_potential_operator_intertwining i t b k l c.1 c.2.1 c.2.2 f)
    _ = ∑ a : SpinIndex, ∑ p : SpaceIndex, ∑ q : SpaceIndex,
        (∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex,
          (d * G k l α b) * (S a b * (O p k * O q l))) • X (a, p, q) := by
      simpa only [Fintype.sum_prod_type] using refold_weighted_sum
        (fun u : SpaceIndex × SpaceIndex × SpinIndex => d * G u.1 u.2.1 α u.2.2)
        (fun (u : SpaceIndex × SpaceIndex × SpinIndex) (v : SpinIndex × SpaceIndex × SpaceIndex) =>
          S v.1 u.2.2 * (O v.2.1 u.1 * O v.2.2 u.2.1)) X
    _ = ∑ a : SpinIndex, ∑ p : SpaceIndex, ∑ q : SpaceIndex,
        (∑ ν : SpinIndex, S ν α * (d * G p q ν a)) • X (a, p, q) := by
      simp only [hcoeff]
    _ = ∑ ν : SpinIndex, S ν α •
        (∑ a : SpinIndex, ∑ p : SpaceIndex, ∑ q : SpaceIndex, (d * G p q ν a) • X (a, p, q)) := by
      symm
      simpa only [Fintype.sum_prod_type] using refold_weighted_sum
        (fun ν : SpinIndex => S ν α)
        (fun (ν : SpinIndex) (v : SpinIndex × SpaceIndex × SpaceIndex) => d * G v.2.1 v.2.2 ν v.1) X
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ν _
      let term (a : SpinIndex) (u : SpaceIndex × SpaceIndex) : SmoothCore 2 :=
        (d * G u.1 u.2 ν a) • X (a, u.1, u.2)
      have hswap : (∑ a : SpinIndex, ∑ u : SpaceIndex × SpaceIndex, term a u) =
          ∑ u : SpaceIndex × SpaceIndex, ∑ a : SpinIndex, term a u :=
        Finset.sum_comm
      exact congrArg (fun y : SmoothCore 2 => S ν α • y)
        (by simpa only [Fintype.sum_prod_type] using hswap)

set_option maxRecDepth 4096 in
/-- Covariance of the complete literal potential on the original paired smooth core. -/
theorem pairedPotential_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (pairedPotential α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        pairedPotential ν (pairedPlaneCoreAction i t f) := by
  simp only [pairedPotential_apply, map_sum, Finset.smul_sum]
  calc
    _ = ∑ c : ColorTriple, ∑ ν : SpinIndex,
        (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
          potentialColor c ν (pairedPlaneCoreAction i t f) :=
      Finset.sum_congr rfl fun c _ => potential_color_covariance i hi t α c f
    _ = _ := Finset.sum_comm

#print axioms pairedPotential_eq_literalPotential
#print axioms pairedPotential_covariance
end
end FCP.BFSSP3AuxHardyG18HBD18
