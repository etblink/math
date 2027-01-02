import NativeClosedGraph
import OAI.MathematicalPhysics.BFSS.DeformedCharge
namespace FCP.BMNMassCov
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open scoped BigOperators
variable {N : ℕ}

theorem native_matrix_split (M : AlgebraData N) (h m : ℝ) (x : Boson N) (c : ColorIndex N) :
    M.deformedPotentialMatrix h m x c =
      M.deformedPotentialMatrix h 0 x c + m • massMatrix M.gamma (fun i => x (i,c)) := by
  unfold deformedPotentialMatrix BFSSGamma.bracketMassMatrix
  rw [zero_smul, add_zero]
  rfl

theorem native_potential_eval_split (M : AlgebraData N) (h m : ℝ)
    (a : SpinIndex) (f : SmoothCore N) (x : Boson N) :
    M.deformedPotentialMultiplier h m x a (f x) =
      M.deformedPotentialMultiplier h 0 x a (f x) + (m : ℂ) • nativeOrdered M a f x := by
  rw [native_mass_eval]
  simp only [deformedPotentialMultiplier, cliffordLinear, deformedPotentialCoefficients,
    Fintype.sum_prod_type, _root_.sum_apply, IsSMulApply.smul_apply, native_matrix_split M h m x,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Complex.coe_smul]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Complex.ofReal_mul, Complex.coe_smul]
  rfl

theorem literal_deformed_split (M : AlgebraData N) (h m : ℝ) (a : SpinIndex) (f : SmoothCore N) :
    M.deformedCoreCharge h m a f =
      M.deformedCoreCharge h 0 a f + (m : ℂ) • nativeOrdered M a f := by
  apply DFunLike.ext
  intro x
  change M.deformedCoreCharge h m a f x =
    M.deformedCoreCharge h 0 a f x + (m : ℂ) • nativeOrdered M a f x
  rw [M.deformedCoreCharge_apply, M.deformedCoreCharge_apply, native_potential_eval_split]
  abel

theorem literal_deformed_eq_of_base (M : AlgebraData N)
    (hbase : ∀ a f, M.deformedCoreCharge 1 0 a f = M.charge a f)
    (m : ℝ) (a : SpinIndex) (f : SmoothCore N) :
    M.deformedCoreCharge 1 m a f = nativeCharge M m a f := by
  rw [literal_deformed_split, hbase]
  rfl

#print axioms native_matrix_split
#print axioms native_potential_eval_split
#print axioms literal_deformed_split
#print axioms literal_deformed_eq_of_base
end
end FCP.BMNMassCov
