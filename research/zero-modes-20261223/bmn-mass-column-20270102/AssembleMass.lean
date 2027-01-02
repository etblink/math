import SpinPolar
import ChargeColumn
namespace FCP.BMNMassCov
noncomputable section
open scoped BigOperators
variable {I C A : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Ring A] [Algebra ℝ A]
def massMatrix (g : Axis → Matrix I I ℝ) (x : Axis → ℝ) : Matrix I I ℝ :=
  weightField (fun i => g i * polarization g) weight x
def massColumn (g : Axis → Matrix I I ℝ) (x : Axis → C → ℝ)
    (q : C → I → A) (a : I) : A :=
  ∑ c, column (massMatrix g (fun i => x i c)) (q c) a

theorem source_style_mass_column (g : Axis → Matrix I I ℝ) (S : Matrix I I ℝ)
    (q : C → I → A) (U : A) (t : ℝ) (x : Axis → C → ℝ) (a : I)
    (hg : ∀ i, S * g i = (∑ j, rotation t j i • g j) * S)
    (hq : ∀ c b, U * q c b = column S (q c) b * U) :
    U * massColumn g (fun i c => pullCoord (rotation t) (fun k => x k c) i) q a =
      (∑ n, S n a • massColumn g x q n) * U := by
  unfold massColumn
  rw [Finset.mul_sum]
  calc
    _ = ∑ c, (∑ n, S n a • column (massMatrix g (fun i => x i c)) (q c) n) * U := by
      apply Finset.sum_congr rfl
      intro c _
      exact charge_column S _ _ (q c) U a
        (plane_mass_intertwine g S t (fun i => x i c) hg) (hq c)
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_comm]
      simp only [Finset.smul_sum]
#print axioms source_style_mass_column
end
end FCP.BMNMassCov
