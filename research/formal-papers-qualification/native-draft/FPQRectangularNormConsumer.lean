import FPQRectangularNorm
import FPQRectangularConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQRectangularNormConsumer
open FPQRectangularNorm
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem tangential_component_bound [FiniteDimensional ℝ E]
    (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E) {a b δ : ℝ}
    (hab : 0 < a + b) (hJ : Isometry J) (hQ : Isometry Q)
    (hA : A.adjoint = A) (hB : B.adjoint = B)
    (ha : ∀ u : E, ‖u‖ = 1 → a ≤ ⟪u, A u⟫_ℝ)
    (hb : ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v, B v⟫_ℝ)
    (hE : ‖Q.comp B - J.comp A‖ ≤ δ) :
    ‖J.comp (J.adjoint.comp Q - 1)‖ ≤ 2 * δ / (a + b) := by
  let R := Q.comp B - J.comp A
  have hJn := isometry_norm_le_one J hJ
  have hQn := isometry_norm_le_one Q hQ
  have hJa : ‖J.adjoint‖ = ‖J‖ := LinearIsometryEquiv.norm_map _ J
  have hRa : ‖R.adjoint‖ = ‖R‖ := LinearIsometryEquiv.norm_map _ R
  have hR : ‖R‖ ≤ δ := hE
  have h1 : ‖J.adjoint.comp R‖ ≤ δ := calc
    ‖J.adjoint.comp R‖ ≤ ‖J.adjoint‖ * ‖R‖ := J.adjoint.opNorm_comp_le R
    _ ≤ 1 * ‖R‖ := mul_le_mul_of_nonneg_right (hJa.trans_le hJn) (norm_nonneg _)
    _ ≤ δ := by simpa using hR
  have h2 : ‖R.adjoint.comp Q‖ ≤ δ := calc
    ‖R.adjoint.comp Q‖ ≤ ‖R.adjoint‖ * ‖Q‖ := R.adjoint.opNorm_comp_le Q
    _ ≤ ‖R.adjoint‖ * 1 := mul_le_mul_of_nonneg_left hQn (norm_nonneg _)
    _ ≤ δ := by simpa [hRa] using hR
  have hs := FPQRectangularConsumer.tangential_residual_bound J Q A B hJ hQ hA hB ha hb
  change (a + b) * ‖J.adjoint.comp Q - 1‖ ≤ ‖J.adjoint.comp R - R.adjoint.comp Q‖ at hs
  have ht := (hs.trans (norm_sub_le _ _)).trans (add_le_add h1 h2)
  have hx : ‖J.adjoint.comp Q - 1‖ ≤ 2 * δ / (a + b) := by
    apply (le_div_iff₀ hab).2
    linarith
  calc
    ‖J.comp (J.adjoint.comp Q - 1)‖ ≤ ‖J‖ * ‖J.adjoint.comp Q - 1‖ :=
      J.opNorm_comp_le _
    _ ≤ 1 * ‖J.adjoint.comp Q - 1‖ := mul_le_mul_of_nonneg_right hJn (norm_nonneg _)
    _ ≤ _ := by simpa using hx

theorem perpendicular_component_bound
    (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E) {b δ : ℝ}
    (hbpos : 0 < b) (hδ : 0 ≤ δ) (hJ : Isometry J)
    (hB : B.adjoint = B)
    (hb : ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v, B v⟫_ℝ)
    (hE : ‖Q.comp B - J.comp A‖ ≤ δ) :
    ‖(1 - J.comp J.adjoint).comp Q‖ ≤ δ / b := by
  let P : F →L[ℝ] F := 1 - J.comp J.adjoint
  have hP : ‖P‖ ≤ 1 := complement_norm_le_one J hJ
  have hres := FPQRectangular.perpendicular_residual J Q A B
    (J.isometry_iff_adjoint_comp_self.mp hJ)
  have hDB : ‖(P.comp Q).comp B‖ ≤ δ := calc
    ‖(P.comp Q).comp B‖ = ‖P.comp (Q.comp B)‖ := rfl
    _ = ‖P.comp (Q.comp B - J.comp A)‖ := congrArg norm hres
    _ ≤ ‖P‖ * ‖Q.comp B - J.comp A‖ := P.opNorm_comp_le _
    _ ≤ 1 * ‖Q.comp B - J.comp A‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ ≤ δ := by simpa using hE
  exact coercive_right_factor_bound (P.comp Q) B hbpos hδ hB hb hDB

/-- Rectangular polar stability for supplied isometric factorizations. -/
theorem rectangular_polar_error_bound [FiniteDimensional ℝ E]
    (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E) {a b δ : ℝ}
    (hab : 0 < a + b) (hbpos : 0 < b) (hδ : 0 ≤ δ)
    (hJ : Isometry J) (hQ : Isometry Q)
    (hA : A.adjoint = A) (hB : B.adjoint = B)
    (ha : ∀ u : E, ‖u‖ = 1 → a ≤ ⟪u, A u⟫_ℝ)
    (hb : ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v, B v⟫_ℝ)
    (hE : ‖Q.comp B - J.comp A‖ ≤ δ) :
    ‖Q - J‖ ≤ Real.sqrt ((2 * δ / (a + b)) ^ 2 + (δ / b) ^ 2) := by
  exact FPQRectangularConsumer.rectangular_component_bound J Q hJ
    (div_nonneg (mul_nonneg (by norm_num) hδ) hab.le)
    (div_nonneg hδ hbpos.le)
    (tangential_component_bound J Q A B hab hJ hQ hA hB ha hb hE)
    (perpendicular_component_bound J Q A B hbpos hδ hJ hB hb hE)

#print axioms FPQRectangularNormConsumer.tangential_component_bound
#print axioms FPQRectangularNormConsumer.perpendicular_component_bound
#print axioms FPQRectangularNormConsumer.rectangular_polar_error_bound
end FPQRectangularNormConsumer
