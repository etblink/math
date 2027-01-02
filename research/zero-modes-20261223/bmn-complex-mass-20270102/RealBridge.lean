import AssembleMass
namespace FCP.BMNMassCov
variable {I C A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [Algebra ℝ A] [IsScalarTower ℝ ℂ A]
theorem gamma_real (g : Axis → Matrix I I ℝ) (S : Matrix I I ℝ) (t : ℝ)
    (h : ∀ i, S.map Complex.ofReal * (g i).map Complex.ofReal =
      (∑ j, ((rotation t j i : ℝ) : ℂ) • (g j).map Complex.ofReal) * S.map Complex.ofReal)
    (i : Axis) : S * g i = (∑ j, rotation t j i • g j) * S := by
  ext a b
  apply Complex.ofReal_injective
  have he := congrArg (fun M : Matrix I I ℂ => M a b) (h i)
  simpa [Matrix.mul_apply, Matrix.sum_apply, Matrix.map_apply] using he

theorem theta_real (S : Matrix I I ℝ) (U : A) (q : C → I → A)
    (h : ∀ c b, U * q c b = ∑ a, (S.map Complex.ofReal a b) • (q c a * U))
    (c : C) (b : I) : U * q c b = column S (q c) b * U := by
  rw [h, column, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.map_apply, smul_mul_assoc]
  exact IsScalarTower.algebraMap_smul ℂ (S a b) (q c a * U)
theorem complex_mass_column [DecidableEq I] [Fintype C]
    (g : Axis → Matrix I I ℝ) (S : Matrix I I ℝ) (t : ℝ)
    (U : A) (q : C → I → A) (x : Axis → C → ℝ) (a : I)
    (h : ∀ i, S.map Complex.ofReal * (g i).map Complex.ofReal =
      (∑ j, ((rotation t j i : ℝ) : ℂ) • (g j).map Complex.ofReal) * S.map Complex.ofReal)
    (hq : ∀ c b, U * q c b = ∑ n, (S.map Complex.ofReal n b) • (q c n * U)) :
    U * massColumn g (fun i c => pullCoord (rotation t) (fun k => x k c) i) q a =
      (∑ n, S n a • massColumn g x q n) * U :=
  source_style_mass_column g S q U t x a (gamma_real g S t h) (theta_real S U q hq)
#print axioms gamma_real
#print axioms theta_real
#print axioms complex_mass_column
end FCP.BMNMassCov
