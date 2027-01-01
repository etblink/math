import ScaledSourceEnergy
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
noncomputable section
open scoped Matrix BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

def mu (i : SpaceIndex) : ℝ := if i < 3 then 2 else -1

def bmnRow (G : SpaceIndex → GammaMatrix) (v : SpinIndex → ℝ)
    (i : SpaceIndex) (b : SpinIndex) : ℝ :=
  mu i * (G i *ᵥ (G 0 *ᵥ (G 1 *ᵥ (G 2 *ᵥ v)))) b

theorem column_eq (G : SpaceIndex → GammaMatrix) (v : SpinIndex → ℝ)
    (x : SpaceIndex → ℝ) (b : SpinIndex) :
    (∑ a, (∑ i, (mu i * x i) • (G i * (G 0 * G 1 * G 2))) b a * v a) =
      ∑ i, x i * bmnRow G v i b := by
  change ((∑ i, (mu i * x i) • (G i * (G 0 * G 1 * G 2))) *ᵥ v) b = _
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bmnRow]
  exact Finset.sum_congr rfl fun i _ => by ring

def orderedField (M : AlgebraData N) (a : SpaceIndex → SpinIndex → ℝ) : SourceEnd N :=
  ∑ p : FermionLabel N, M.fermionAction p.1 p.2 *
    (∑ i, (a i p.1 : ℂ) • position i p.2)

theorem ordered_eq (M : AlgebraData N) (a : SpaceIndex → SpinIndex → ℝ) :
    orderedField M a = linearField M (fun i b => (a i b : ℂ)) := by
  unfold orderedField linearField
  simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rfl

theorem bmn_transport (M : AlgebraData N) (v : SpinIndex → ℝ)
    (h m : ℝ) (hh : 0 < h) :
    ∃ (s : ℝ) (hs : 0 < s), s^3 = h ∧ ∀ f : SmoothCore N,
    scaledSourceCharge M h v (dilate s hs f) +
      (m : ℂ) • orderedField M (bmnRow M.gamma v) (dilate s hs f) =
    (s : ℂ) • dilate s hs (sourceAllSpinorCharge M v f +
      ((m/s^2 : ℝ) : ℂ) • orderedField M (bmnRow M.gamma v) f) := by
  rw [ordered_eq]
  exact all_positive_coupling_transport M h m hh v (fun i b => (bmnRow M.gamma v i b : ℂ))
end
end FCP.BMNDilation
#print axioms FCP.BMNDilation.column_eq
#print axioms FCP.BMNDilation.ordered_eq
#print axioms FCP.BMNDilation.bmn_transport
