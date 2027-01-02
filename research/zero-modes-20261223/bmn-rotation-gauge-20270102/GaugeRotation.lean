import GaugeCAR
import GaugeLabels
namespace FCP.BMNGauge
noncomputable section
variable {I C L D : Type*} [Fintype I] [Fintype C] [DecidableEq C] [Fintype L]
    [NormedRing D] [NormedAlgebra ℂ D] [NormedAlgebra ℝ D] [Nontrivial D]
theorem labeled_rotation_gauge (e : I × C ≃ L) (K : Matrix I I ℝ)
    (Q : L → D) (R : Matrix C C ℝ) (U : D) (hU : IsUnit U)
    (a₀ : I) (lam : ℝ) (hlam : lam ≠ 0)
    (hcar : ∀ c d, Q (e (a₀,c)) * Q (e (a₀,d)) + Q (e (a₀,d)) * Q (e (a₀,c)) =
      if c = d then lam • (1 : D) else 0)
    (hq : ∀ a c, U * Q (e (a,c)) =
      colorColumn R (fun a c => Q (e (a,c))) a c * U) (t : ℝ) :
    Commute U (NormedSpace.exp ((t : ℂ) • labelBivector e K Q)) := by
  have hR := gauge_orthogonal_of_car R (fun c => Q (e (a₀,c))) U lam hlam hU hcar
    (hq a₀)
  rw [label_bivector_reindex]
  exact spin_exponential_gauge R K (fun a c => Q (e (a,c))) U hR hq t

#print axioms labeled_rotation_gauge
end
end FCP.BMNGauge
