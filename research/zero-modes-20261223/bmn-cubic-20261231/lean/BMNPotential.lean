import BMNChargeSplit
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNMassAlgebra
variable {N : ℕ} (M : AlgebraData N)

theorem potential_row (hG : ∀ i, M.gamma i = G i) (s : Fin 3) (r : FermionLabel N) :
    potentialCoeff M s r = ∑ b, ∑ c, ∑ i, ∑ j,
      ((1 / 2 * M.structureConstant r.2 b c * realBracketTwo i j (unitV s) r.1 : ℝ) : ℂ) •
        (coord i b * coord j c) := by
  unfold potentialCoeff RotationAlgebra.pot
  simp only [Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← unit_gammaTwo_row M hG i j]
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun α _ => mul_left_comm _ _ _

theorem potential_comm (s : Fin 3) (r : FermionLabel N) (z : SourceEnd N)
    (hz : ∀ i a, Commute (coord i a) z) : Commute (potentialCoeff M s r) z := by
  unfold potentialCoeff RotationAlgebra.pot
  refine Commute.sum_left _ _ _ fun α _ => Commute.smul_left ?_ _
  exact Commute.sum_left _ _ _ fun b _ => Commute.sum_left _ _ _ fun c _ =>
    Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
      ((hz i b).mul_left (hz j c)).smul_left _

theorem potential_cross (s : Fin 3) :
    potentialOp M s * massOp M s + massOp M s * potentialOp M s =
      ∑ r : FermionLabel N, massCoefficient s r * potentialCoeff M s r := by
  unfold potentialOp massOp massCoefficient
  apply potential_mass
  · exact sourceFermionAction_CAR M
  · exact fun i a r => (core_relations M).xt i a r.1 r.2
  · exact fun r t => potential_comm M s r _ fun i a => (core_relations M).xt i a t.1 t.2
  · exact fun r j b => potential_comm M s r _ fun i a => (core_relations M).xx i a j b

#print axioms potential_row
#print axioms potential_cross
