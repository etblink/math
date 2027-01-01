import BMNPotential
import BMNCubicCore
import BMNReorder
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNMassAlgebra
variable {N : ℕ} (M : AlgebraData N)

theorem potential_evaluated (hG : ∀ i, M.gamma i = G i) (s : Fin 3) :
    potentialOp M s * massOp M s + massOp M s * potentialOp M s =
      (-6 : ℂ) • volume M 0 1 2 := by
  rw [potential_cross, ← cubic_core M hG s, Fintype.sum_prod_type]
  simp only [massCoefficient, coefficient, potential_row M hG, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [reorder]
  simp only [pairC, volume, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [cubicRow, realDot, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 1
  ring

#print axioms potential_evaluated
