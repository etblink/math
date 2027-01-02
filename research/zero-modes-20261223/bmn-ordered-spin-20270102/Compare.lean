import Ordered
import Mathlib.Analysis.Complex.Basic
namespace FCP.BMNFinite
noncomputable section
abbrev Space := Fin 9
abbrev Spin := Fin 16
abbrev Mat := Matrix Spin Spin ℝ
variable {A C : Type*} [Ring A] [Algebra ℂ A] [Fintype C]
theorem move {B : Type*} [AddCommMonoid B] {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] (F : I → J → K → B) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  rw [Finset.sum_comm (f := fun c a => ∑ b, F a b c)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-! ### The operators. -/
variable (G : Space → Mat) (f : C → C → C → ℝ) (x p : Space → C → A) (t : Spin → C → A)

/-- `x_i · p_j - x_j · p_i - (i/4) t γ^iγ^j t`. -/
def J (i j : Space) : A :=
  ∑ a, (x i a * p j a - x j a * p i a) -
    (Complex.I / 4) • ∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)


variable [Algebra ℝ A] [IsScalarTower ℝ ℂ A]
theorem lift_real (r : ℝ) (v : A) : (r : ℂ) • v = r • v := IsScalarTower.algebraMap_smul ℂ r v
def compressed (i j : Space) : A :=
  ∑ c, ((pairList i j).map (term (fun r => t r c))).sum

theorem spin_match (i j : Space) (h : i < j)
    (hg : ∀ p q, (G i * G j) p q = if partner i j p = q then (coeff i j p : ℝ) else 0)
    (ha : ∀ c p q, p ≠ q → t p c * t q c = -(t q c * t p c)) :
    compressed t i j =
    ∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a) := by
  rw [move]
  apply Finset.sum_congr rfl
  intro c _
  rw [ordered i j _ h (ha c)]
  simp only [hg, lift_real]

theorem paper_match (D : Space → C → A) (i j : Space) (h : i < j)
    (hg : ∀ p q, (G i * G j) p q = if partner i j p = q then (coeff i j p : ℝ) else 0)
    (ha : ∀ c p q, p ≠ q → t p c * t q c = -(t q c * t p c)) :
    -J G x (fun k a => (-Complex.I) • D k a) t i j =
      Complex.I • ((1/4 : ℝ) • compressed t i j +
        ∑ a, (x i a * D j a - x j a * D i a)) := by
  rw [spin_match G t i j h hg ha]
  unfold J
  simp only [mul_smul_comm,← smul_sub,← Finset.smul_sum]
  rw [smul_add,← lift_real (1/4 : ℝ),smul_smul]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show Complex.I * (1/4 : ℂ) = Complex.I / 4 by ring,neg_smul]
  abel
#print axioms spin_match
#print axioms paper_match
end
end FCP.BMNFinite
