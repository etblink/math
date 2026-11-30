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

private abbrev PotentialIndex := SpaceIndex × SpaceIndex × SpinIndex

private def potentialWeight (c : ColorTriple) (α : SpinIndex) (u : PotentialIndex) : ℂ :=
  (↑(1 / 2 : ℝ) : ℂ) * (↑(pairedAlgebraData.structureConstant c.1 c.2.1 c.2.2) : ℂ) *
    (↑(pairedAlgebraData.gammaTwo u.1 u.2.1 α u.2.2) : ℂ)

private def potentialTerm (c : ColorTriple) (u : PotentialIndex) (f : SmoothCore 2) :
    SmoothCore 2 :=
  pairedAlgebraData.fermionAction u.2.2 c.1
    (AlgebraData.position (N := 2) u.1 c.2.1 (AlgebraData.position (N := 2) u.2.1 c.2.2 f))

set_option maxRecDepth 4096 in
private theorem potentialColor_eq_sum (c : ColorTriple) (α : SpinIndex) (f : SmoothCore 2) :
    potentialColor c α f =
      ∑ u : PotentialIndex, potentialWeight c α u • potentialTerm c u f := by
  unfold potentialColor
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro b _
  unfold potentialWeight potentialTerm
  rw [Complex.ofReal_mul, Complex.ofReal_mul]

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
  let mix (u v : PotentialIndex) : ℂ :=
    S v.2.2 u.2.2 * (O v.1 u.1 * O v.2.1 u.2.1)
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
  have hOperator (u : PotentialIndex) :
      W (potentialTerm c u f) =
        ∑ v : PotentialIndex, mix u v • potentialTerm c v (W f) := by
    let term (v : PotentialIndex) : SmoothCore 2 := mix u v • potentialTerm c v (W f)
    calc
      _ = ∑ a : SpinIndex, ∑ p : SpaceIndex, ∑ q : SpaceIndex, term (p, q, a) := by
        simpa only [term, mix, S, O, W, potentialTerm] using
          paired_potential_operator_intertwining i t u.2.2 u.1 u.2.1 c.1 c.2.1 c.2.2 f
      _ = ∑ a : SpinIndex, ∑ v : SpaceIndex × SpaceIndex, term (v.1, v.2, a) := by
        simp only [Fintype.sum_prod_type]
      _ = ∑ v : SpaceIndex × SpaceIndex, ∑ a : SpinIndex, term (v.1, v.2, a) := Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type, term]
  have hWeighted (v : PotentialIndex) :
      (∑ u : PotentialIndex, potentialWeight c α u * mix u v) =
        ∑ ν : SpinIndex, S ν α * potentialWeight c ν v := by
    simpa only [Fintype.sum_prod_type, potentialWeight, mix] using hcoeff v.2.2 v.1 v.2.1
  simp only [potentialColor_eq_sum]
  calc
    _ = ∑ u : PotentialIndex, ∑ v : PotentialIndex,
        (potentialWeight c α u * mix u v) • potentialTerm c v (W f) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [map_smul]
      calc
        _ = potentialWeight c α u •
            (∑ v : PotentialIndex, mix u v • potentialTerm c v (W f)) :=
          congrArg (fun g : SmoothCore 2 => potentialWeight c α u • g) (hOperator u)
        _ = _ := by simp only [Finset.smul_sum, smul_smul]
    _ = ∑ v : PotentialIndex, ∑ u : PotentialIndex,
        (potentialWeight c α u * mix u v) • potentialTerm c v (W f) := Finset.sum_comm
    _ = ∑ v : PotentialIndex,
        (∑ ν : SpinIndex, S ν α * potentialWeight c ν v) • potentialTerm c v (W f) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_smul, hWeighted v]
    _ = ∑ v : PotentialIndex, ∑ ν : SpinIndex,
        (S ν α * potentialWeight c ν v) • potentialTerm c v (W f) := by
      simp only [Finset.sum_smul]
    _ = ∑ ν : SpinIndex, ∑ v : PotentialIndex,
        (S ν α * potentialWeight c ν v) • potentialTerm c v (W f) := Finset.sum_comm
    _ = _ := by simp only [Finset.smul_sum, smul_smul, S, W]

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
