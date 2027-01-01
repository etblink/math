import BMNMassContraction
import BMNMassSpinBase

/-! Combine the Weyl-CAR calculation with the exact normalized gamma
tables. The formula retains the paper R-table in x_j p_i order. -/
set_option autoImplicit false
namespace FCP.BMNMassAlgebra
noncomputable section
open scoped BigOperators Matrix
open FCP.BMNR1

variable {R C : Type*} [Ring R] [Algebra ℂ R]
  [Fintype C] [DecidableEq C]

def kineticSpinTable (k : Fin 3) (p q : Spin) : ℝ :=
    -3 * realT (lift (basis q)) p -
      (((planeCoeff k 0 1 : ℝ) / 4) * (G 0 *ᵥ (G 1 *ᵥ lift (basis q))) p +
       ((planeCoeff k 3 4 : ℝ) / 4) * (G 3 *ᵥ (G 4 *ᵥ lift (basis q))) p +
       ((planeCoeff k 5 6 : ℝ) / 4) * (G 5 *ᵥ (G 6 *ᵥ lift (basis q))) p +
       ((planeCoeff k 7 8 : ℝ) / 4) * (G 7 *ᵥ (G 8 *ᵥ lift (basis q))) p)

theorem kinetic_mass_normalized (p x : Axis → C → R) (t : Spin × C → R) (k : Fin 3)
    (hcar : ∀ r s, t r * t s + t s * t r = if r = s then 1 else 0)
    (hpt : ∀ i c s, Commute (p i c) (t s))
    (hxt : ∀ i c s, Commute (x i c) (t s))
    (hpx : ∀ i c j d, p i c * x j d - x j d * p i c =
      if i = j ∧ c = d then (-Complex.I) • 1 else 0) :
    linearField p (fun i => realA i (unitV k)) t *
      linearField x (fun i => realMass i (unitV k)) t +
    linearField x (fun i => realMass i (unitV k)) t *
      linearField p (fun i => realA i (unitV k)) t =
    (∑ c, ∑ j : Axis, ∑ i : Axis, (((rExpected k i j : ℝ) / 4 : ℝ) : ℂ) • (x j c * p i c)) +
      (-Complex.I / 4) • spinBilinear t (kineticSpinTable k) := by
  rw [kinetic_mass p x _ _ t hcar hpt hxt hpx, differentiated_term]
  have hr (i j : Axis) :
      BMNMassAlgebra.dot (realMass j (unitV k)) (realA i (unitV k)) =
        (rExpected k i j : ℝ) / 4 := by
    rw [← unit_rotation_table]
    exact Finset.sum_congr rfl fun β _ => mul_comm _ _
  simp only [hr]
  rw [spinBilinear_double_skew t _ hcar (unit_trace k), smul_smul]
  have hf : (fun p q : Spin => 2 *
      ((∑ i : Axis, realA i (unitV k) p * realMass i (unitV k) q) -
       ∑ i : Axis, realA i (unitV k) q * realMass i (unitV k) p)) = kineticSpinTable k := by
    funext p q
    rw [← Finset.sum_sub_distrib]
    exact unit_skew_contraction k p q
  rw [hf]
  congr 1
  congr 1
  ring

end
end FCP.BMNMassAlgebra
#print axioms FCP.BMNMassAlgebra.kinetic_mass_normalized
