import CasimirAlgebra

/-! LOCAL CANDIDATE, not qualified. The harmonic cubic: the middle ordering is the mean of the two outer ones.

For colours `c ≠ d` the symmetric tensor `T_ccc = 1`, `T_cdd = T_dcd = T_ddc = -1` is the real part of a cube of a null vector.
For it and any two spatial labels `i, k` the double commutators cancel (`double_zero`), because
`E_c³ = E_d²E_c + E_dE_cE_d + E_cE_d²` for the colour matrices. Consequence (`middle`): `2 M = L + R`. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.H3Algebra
noncomputable section
open Finset Matrix FCP.CarBilinear FCP.ColourSpin FCP.CasimirAlgebra
open scoped Kronecker

/-- The colour matrices annihilate harmonic cubics. -/
theorem harmonic : ∀ c d : Fin 3, c ≠ d → E c * E c * E c - E d * E d * E c - E d * E c * E d - E c * E d * E d = 0 := by
  have h : ∀ c d : Fin 3, c ≠ d → ∀ i j : Fin 3,
      (∑ k, (∑ l, eps c i l * eps c l k) * eps c k j) - (∑ k, (∑ l, eps d i l * eps d l k) * eps c k j) - (∑ k, (∑ l, eps d i l * eps c l k) * eps d k j) - (∑ k, (∑ l, eps c i l * eps d l k) * eps d k j) = 0 := by decide +kernel
  intro c d hcd
  ext i j
  have := congrArg (Int.cast (R := ℂ)) (h c d hcd i j)
  simp only [Matrix.sub_apply, Matrix.mul_apply, E, Matrix.zero_apply]
  push_cast at this ⊢
  exact this

theorem Mk_skew (p : Fin 9 × Fin 3) : (Mk p)ᵀ = -Mk p := by
  have h1 : ∀ i α β, FCP.ChargeProjectors.e1 i β α = FCP.ChargeProjectors.e1 i α β := e1_symm
  have h2 : ∀ a b c : Fin 3, eps a c b = -eps a b c := by decide
  ext ⟨α, b⟩ ⟨β, c⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Mk, Matrix.kroneckerMap_apply, G, E, h1 _ α β, h2 _ b c]
  push_cast; ring

/-- `[K_a, [K_b, K_c]]` as a matrix. -/
def dcm (a b c : Fin 9 × Fin 3) : Matrix Idx Idx ℂ := Mk a * (Mk b * Mk c - Mk c * Mk b) - (Mk b * Mk c - Mk c * Mk b) * Mk a

theorem dcm_zero (i k : Fin 9) {c d : Fin 3} (h : c ≠ d) :
    dcm (i, c) (k, c) (i, c) - dcm (i, d) (k, d) (i, c) - dcm (i, d) (k, c) (i, d) - dcm (i, c) (k, d) (i, d) = 0 := by
  have e (a b c : Fin 3) : dcm (i, a) (k, b) (i, c) = (G i * G k * G i) ⊗ₖ (E a * E b * E c) - (G i * G i * G k) ⊗ₖ (E a * E c * E b) - (G k * G i * G i) ⊗ₖ (E b * E c * E a) + (G i * G k * G i) ⊗ₖ (E c * E b * E a) := by
    unfold dcm Mk
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]; abel
  rw [e, e, e, e]
  have q := harmonic c d h
  ext ⟨α, x⟩ ⟨β, y⟩
  have q := congrFun (congrFun q x) y
  simp only [Matrix.sub_apply, Matrix.zero_apply] at q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply]
  linear_combination (2 * (G i * G k * G i) α β - (G i * G i * G k) α β - (G k * G i * G i) α β) * q

/-- Twice the middle ordering is the sum of the outer ones. -/
def Mid {A : Type*} [Ring A] (κ : Fin 9 × Fin 3 → A) (i k : Fin 9) (c d : Fin 3) : Prop :=
    (κ (i, c) * κ (k, c) * κ (i, c) - κ (i, d) * κ (k, d) * κ (i, c) - κ (i, d) * κ (k, c) * κ (i, d) - κ (i, c) * κ (k, d) * κ (i, d)) +
      (κ (i, c) * κ (k, c) * κ (i, c) - κ (i, d) * κ (k, d) * κ (i, c) - κ (i, d) * κ (k, c) * κ (i, d) - κ (i, c) * κ (k, d) * κ (i, d)) =
      ((κ (i, c) * κ (i, c) - κ (i, d) * κ (i, d)) * κ (k, c) - (κ (i, c) * κ (i, d) + κ (i, d) * κ (i, c)) * κ (k, d)) +
      (κ (k, c) * (κ (i, c) * κ (i, c) - κ (i, d) * κ (i, d)) - κ (k, d) * (κ (i, c) * κ (i, d) + κ (i, d) * κ (i, c)))

variable {A : Type*} [Ring A] [Algebra ℂ A] {θ : Idx → A} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0)
include car

theorem dbl_eq (a b c : Fin 9 × Fin 3) : K θ a * (K θ b * K θ c - K θ c * K θ b) - (K θ b * K θ c - K θ c * K θ b) * K θ a = (-4 : ℂ) • X θ (dcm a b c) := by
  have s : (Mk b * Mk c - Mk c * Mk b)ᵀ = -(Mk b * Mk c - Mk c * Mk b) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Mk_skew, Mk_skew]; simp
  unfold K
  rw [X_bracket car (Mk_skew b) (Mk_skew c), mul_smul_comm, smul_mul_assoc, ← smul_sub, X_bracket car (Mk_skew a) s, smul_smul]
  congr 1
  linear_combination 4 * Complex.I_mul_I

/-- **`2 M = L + R`** for every pair of labels. -/
theorem middle (i k : Fin 9) {c d : Fin 3} (h : c ≠ d) :
    (2 : ℂ) • (K θ (i, c) * K θ (k, c) * K θ (i, c) - K θ (i, d) * K θ (k, d) * K θ (i, c) - K θ (i, d) * K θ (k, c) * K θ (i, d) - K θ (i, c) * K θ (k, d) * K θ (i, d)) =
      ((K θ (i, c) * K θ (i, c) - K θ (i, d) * K θ (i, d)) * K θ (k, c) - (K θ (i, c) * K θ (i, d) + K θ (i, d) * K θ (i, c)) * K θ (k, d)) +
      (K θ (k, c) * (K θ (i, c) * K θ (i, c) - K θ (i, d) * K θ (i, d)) - K θ (k, d) * (K θ (i, c) * K θ (i, d) + K θ (i, d) * K θ (i, c))) := by
  have z := congrArg (fun M => (-4 : ℂ) • X θ M) (dcm_zero i k h)
  simp only [X_sub, X_zero, smul_sub, smul_zero, ← dbl_eq car] at z
  rw [two_smul, ← sub_eq_zero, ← z]; noncomm_ring

/-- The same without a scalar. -/
theorem middle' (i k : Fin 9) {c d : Fin 3} (h : c ≠ d) : Mid (K θ) i k c d := by
  unfold Mid; rw [← middle car i k h, two_smul]

#print axioms middle
end
end FCP.H3Algebra
