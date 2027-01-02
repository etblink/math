import CARPlane
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
namespace FCP.BMNFinite
noncomputable section
open scoped BigOperators
variable {A : Type*} [Ring A] [Algebra ℝ A]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Half-angle skew coefficient in a coordinate system of disjoint ordered planes. -/
def halfCoeff (p q : κ × Fin 2) : ℝ :=
  if p.1 = q.1 then
    if p.2 = 0 ∧ q.2 = 1 then 1/2
    else if p.2 = 1 ∧ q.2 = 0 then -(1/2)
    else 0
  else 0

def contraction (B : ι → ι → ℝ) (d : ι → A) : A :=
  ∑ p : ι, ∑ q : ι, (B p q / 4 : ℝ) • (d p * d q)

omit [DecidableEq κ] in
theorem contraction_reindex (e : κ × Fin 2 ≃ ι) (B : ι → ι → ℝ) (d : ι → A) :
    contraction B d =
      contraction (fun p q => B (e p) (e q)) (fun p => d (e p)) := by
  unfold contraction
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  rw [← e.sum_comp]

/-- Each oriented plane has two nonzero matrix entries; their contributions
    add rather than cancel because of CAR. -/
theorem half_contraction (d : κ × Fin 2 → A)
    (ha : ∀ k, d (k,1) * d (k,0) = -(d (k,0) * d (k,1))) :
    contraction halfCoeff d = (1/4 : ℝ) • ∑ k : κ, d (k,0)*d (k,1) := by
  unfold contraction
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun q : κ × Fin 2 =>
    (halfCoeff _ q / 4 : ℝ) • (d _ * d q))]
  simp only [Fin.sum_univ_two]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h0 : (∑ j : κ, ((halfCoeff (k,0) (j,0) / 4 : ℝ) • (d (k,0)*d (j,0)) +
      (halfCoeff (k,0) (j,1) / 4 : ℝ) • (d (k,0)*d (j,1)))) =
      (1/8 : ℝ) • (d (k,0)*d (k,1)) := by
    rw [Finset.sum_eq_single k]
    · norm_num [halfCoeff]
    · intro j _ hj
      simp [halfCoeff, Ne.symm hj]
    · simp
  have h1 : (∑ j : κ, ((halfCoeff (k,1) (j,0) / 4 : ℝ) • (d (k,1)*d (j,0)) +
      (halfCoeff (k,1) (j,1) / 4 : ℝ) • (d (k,1)*d (j,1)))) =
      (1/8 : ℝ) • (d (k,0)*d (k,1)) := by
    rw [Finset.sum_eq_single k]
    · norm_num [halfCoeff, ha]
    · intro j _ hj
      simp [halfCoeff, Ne.symm hj]
    · simp
  rw [h0,h1, ← add_smul]
  norm_num

#print axioms contraction_reindex
#print axioms half_contraction
end
end FCP.BMNFinite
