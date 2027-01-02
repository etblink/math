import GaugeContraction
namespace FCP.BMNGauge
noncomputable section
open scoped BigOperators
variable {I C L A : Type*} [Fintype I] [Fintype C] [DecidableEq C] [Fintype L] [Ring A] [Algebra ℝ A]
def labelCoefficient (e : I × C ≃ L) (K : Matrix I I ℝ) (p q : L) : ℝ :=
  if (e.symm p).2 = (e.symm q).2 then K (e.symm p).1 (e.symm q).1 else 0

def labelBivector (e : I × C ≃ L) (K : Matrix I I ℝ) (Q : L → A) : A :=
  ∑ p, ∑ q, (labelCoefficient e K p q / 4) • (Q p * Q q)

theorem label_bivector_reindex (e : I × C ≃ L) (K : Matrix I I ℝ) (Q : L → A) :
    labelBivector e K Q = spinBivector K (fun a c => Q (e (a,c))) := by
  unfold labelBivector spinBivector colorPair
  rw [← e.sum_comp (fun p => ∑ q, (labelCoefficient e K p q / 4) • (Q p * Q q))]
  simp_rw [← e.sum_comp (fun q => (labelCoefficient e K (e _) q / 4) • (Q (e _) * Q q))]
  simp only [labelCoefficient, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

#print axioms label_bivector_reindex
end
end FCP.BMNGauge
