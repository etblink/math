import MassCov
import PlaneWeights
namespace FCP.BMNMassCov
noncomputable section
open scoped BigOperators
variable {A : Type*} [Ring A] [Algebra ℝ A]
def polarization (g : Axis → A) : A := g 0 * g 1 * g 2
theorem fixed_gamma (g : Axis → A) (S : A) (t : ℝ)
    (hg : ∀ i, S * g i = (∑ j, rotation t j i • g j) * S)
    (k : Axis) (h7 : k ≠ 7) (h8 : k ≠ 8) : Commute S (g k) := by
  show S * g k = g k * S
  rw [hg]
  congr 1
  simp_rw [rotation_fixed t k h7 h8]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp
theorem polarization_commute (g : Axis → A) (S : A) (t : ℝ)
    (hg : ∀ i, S * g i = (∑ j, rotation t j i • g j) * S) :
    Commute S (polarization g) :=
  ((fixed_gamma g S t hg 0 (by decide) (by decide)).mul_right
    (fixed_gamma g S t hg 1 (by decide) (by decide))).mul_right
    (fixed_gamma g S t hg 2 (by decide) (by decide))
theorem plane_mass_intertwine (g : Axis → A) (S : A) (t : ℝ) (x : Axis → ℝ)
    (hg : ∀ i, S * g i = (∑ j, rotation t j i • g j) * S) :
    S * weightField (fun i => g i * polarization g) weight (pullCoord (rotation t) x) =
      weightField (fun i => g i * polarization g) weight x * S :=
  mass_intertwine _ g weight x S (polarization g) (rotation_orthogonal t)
    (rotation_weight_commute t) hg (polarization_commute g S t hg)
#print axioms fixed_gamma
#print axioms polarization_commute
#print axioms plane_mass_intertwine
end
end FCP.BMNMassCov
