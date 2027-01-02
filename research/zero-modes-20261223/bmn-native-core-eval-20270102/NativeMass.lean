import PublicTheta
import OAI.MathematicalPhysics.BFSS.Core
namespace FCP.BMNMassCov
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open scoped BigOperators Matrix
variable {N : ℕ}

def nativeRow (M : AlgebraData N) (a : SpinIndex) (i : SpaceIndex) (b : SpinIndex) : ℝ :=
  weight i * (M.gamma i *ᵥ (M.gamma 0 *ᵥ (M.gamma 1 *ᵥ (M.gamma 2 *ᵥ
    (fun j => if j = a then 1 else 0))))) b

def nativeOrdered (M : AlgebraData N) (a : SpinIndex) : Module.End ℂ (SmoothCore N) :=
  ∑ c : ColorIndex N, ∑ b : SpinIndex, M.fermionAction b c *
    (∑ i : SpaceIndex, (nativeRow M a i b : ℂ) • position i c)

def evalC (y : Boson N) : SmoothCore N →ₗ[ℂ] Fermion N where
  toFun f := f y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nativeRow_entry (M : AlgebraData N) (a b : SpinIndex) (i : SpaceIndex) :
    nativeRow M a i b = weight i * (M.gamma i * polarization M.gamma) b a := by
  unfold nativeRow polarization
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [mul_assoc, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem native_mass_eval (M : AlgebraData N) (a : SpinIndex) (y : Boson N) (f : SmoothCore N) :
    nativeOrdered M a f y =
      ∑ c : ColorIndex N, ∑ b : SpinIndex,
        massMatrix M.gamma (fun i => y (i,c)) b a • (M.fermionAction b c f y) := by
  change evalC y (nativeOrdered M a f) = _
  unfold nativeOrdered
  simp only [LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  simp only [massMatrix, weightField, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change M.theta b c ((nativeRow M a i b : ℂ) • ((y (i,c) : ℂ) • f y)) =
    ((weight i * y (i,c)) * (M.gamma i * polarization M.gamma) b a) • M.theta b c (f y)
  rw [map_smul, map_smul, nativeRow_entry, smul_smul, ← Complex.ofReal_mul]
  rw [Complex.coe_smul]
  congr 1
  ring

#print axioms nativeRow_entry
#print axioms native_mass_eval
end
end FCP.BMNMassCov
