import NativeBracket
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3M4W0C2AOriginalBivectorLieDefectTraceBridge
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3M4W0C2B1OriginalFockJacobiCovarianceActionR2

/-! QUALIFICATION CANDIDATE (separate gate). Unconditional original skew-`K` Lie bracket and the W0C2B2 roots.

Original Fock carrier `Fermion 2 →L[ℂ] Fermion 2`, original `Source48Label`, actual `sourceNormalizedGamma` and
`originalSource48BivectorK`, and W0C2A's exact defect `originalSource48K_lieDefect A B = [K(A),K(B)] - K(AB-BA)`.

* `originalSource48K_lieBracket`: `[K(A),K(B)] = K(AB-BA)` for transpose-skew `A` and arbitrary real `B`.
  This is the target W0C2B3 was to obtain from W0C2A's conditional theorem after W0C2B2's centrality. It is
  proved here directly (`FCP.NativeBracket.bivectorK_bracket`: Leibniz rule plus the qualified LB1C1
  covariance), so W0C2A's trace/centralizer route is not used.
* `originalSource48K_lieDefect_eq_zero`: the defect vanishes.
* The four frozen W0C2B2 roots (statements as in the R1/R2 sources, which stopped after two native REDs at the
  third root). Roots 1 and 2 are the R2 compositions of LB1C1, W0C2B0N and W0C2B1 R2; roots 3 and 4 follow from
  the vanishing defect without expanding any commutator.
No physical Spin(9), gauge, domain or spectral claim. -/
set_option autoImplicit false

namespace FCP.W0C2LieBracket
noncomputable section

open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector
open FCP.BFSSP3M4LB1C1OriginalSource48SkewKMajoranaCovariance
open FCP.BFSSP3M4W0C2B0NOriginalSource48RealComplexCoefficientAdapter
open FCP.BFSSP3M4W0C2B1OriginalFockJacobiCovarianceActionR2
open FCP.BFSSP3M4W0C2AOriginalBivectorLieDefectTraceBridge

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2
private abbrev Mat := Matrix Source48Label Source48Label ℝ

theorem entry_skew_of_transpose (A : Mat) (hA : A.transpose = -A) (p q : Source48Label) : A p q = -A q p := by
  have h := congrArg (fun M : Mat => M q p) hA
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

/-- Unconditional original skew-`K` Lie bracket (only `A` skew). -/
theorem originalSource48K_lieBracket (A B : Mat) (hA : A.transpose = -A) :
    originalSource48BivectorK A * originalSource48BivectorK B -
      originalSource48BivectorK B * originalSource48BivectorK A =
      originalSource48BivectorK (A * B - B * A) :=
  FCP.NativeBracket.bivectorK_bracket A B (entry_skew_of_transpose A hA)

/-- W0C2A's exact Lie defect vanishes. -/
theorem originalSource48K_lieDefect_eq_zero (A B : Mat) (hA : A.transpose = -A) :
    originalSource48K_lieDefect A B = 0 := by
  unfold originalSource48K_lieDefect
  exact sub_eq_zero.mpr (originalSource48K_lieBracket A B hA)

/-- W0C2B2 root 1. -/
theorem originalSource48K_skew_complex_gamma_covariance
    (A : Mat) (hA : A.transpose = -A) (k : Source48Label) :
    originalSource48BivectorK A * sourceNormalizedGamma k -
      sourceNormalizedGamma k * originalSource48BivectorK A =
      ∑ p : Source48Label, (originalSource48_complexify A) p k • sourceNormalizedGamma p := by
  calc
    _ = ∑ p : Source48Label, (A p k : ℝ) • sourceNormalizedGamma p :=
      originalSource48BivectorK_skew_commutator_gamma_of_transpose A hA k
    _ = ∑ p : Source48Label, (originalSource48_complexify A) p k • sourceNormalizedGamma p :=
      originalSource48Fock_real_column_to_complex A sourceNormalizedGamma k

/-- W0C2B2 root 2. -/
theorem originalSource48K_skew_bracket_complex_gamma_covariance
    (A B : Mat) (hA : A.transpose = -A) (hB : B.transpose = -B) (k : Source48Label) :
    (originalSource48BivectorK A * originalSource48BivectorK B -
       originalSource48BivectorK B * originalSource48BivectorK A) * sourceNormalizedGamma k -
      sourceNormalizedGamma k *
        (originalSource48BivectorK A * originalSource48BivectorK B -
         originalSource48BivectorK B * originalSource48BivectorK A) =
      ∑ q : Source48Label,
        ((originalSource48_complexify A * originalSource48_complexify B -
          originalSource48_complexify B * originalSource48_complexify A) q k) • sourceNormalizedGamma q :=
  originalFock_commutator_covariance_bracket
    (originalSource48BivectorK A) (originalSource48BivectorK B) sourceNormalizedGamma
    (originalSource48_complexify A) (originalSource48_complexify B)
    (originalSource48K_skew_complex_gamma_covariance A hA)
    (originalSource48K_skew_complex_gamma_covariance B hB) k

/-- W0C2B2 root 3 (the obligation on which R1 and R2 stopped). `hB` is kept to match the frozen statement. -/
theorem originalSource48K_lieDefect_gamma_commutator_zero
    (A B : Mat) (hA : A.transpose = -A) (_hB : B.transpose = -B) (k : Source48Label) :
    originalSource48K_lieDefect A B * sourceNormalizedGamma k -
      sourceNormalizedGamma k * originalSource48K_lieDefect A B = 0 := by
  rw [originalSource48K_lieDefect_eq_zero A B hA, zero_mul, mul_zero, sub_zero]

/-- W0C2B2 root 4: the W0C2A all-48 centralizer premise. -/
theorem originalSource48K_lieDefect_gamma_central
    (A B : Mat) (hA : A.transpose = -A) (hB : B.transpose = -B) :
    ∀ k : Source48Label, Commute (originalSource48K_lieDefect A B) (sourceNormalizedGamma k) := fun k =>
  sub_eq_zero.mp (originalSource48K_lieDefect_gamma_commutator_zero A B hA hB k)

/-- Consistency with W0C2A's conditional route: its theorem, fed root 4, gives the same bracket. -/
theorem lieBracket_via_W0C2A (A B : Mat) (hA : A.transpose = -A) (hB : B.transpose = -B) :
    originalSource48BivectorK A * originalSource48BivectorK B -
      originalSource48BivectorK B * originalSource48BivectorK A =
      originalSource48BivectorK (A * B - B * A) :=
  originalSource48K_lieBracket_of_defect_central A B hA hB (originalSource48K_lieDefect_gamma_central A B hA hB)

#print axioms entry_skew_of_transpose
#print axioms originalSource48K_lieBracket
#print axioms originalSource48K_lieDefect_eq_zero
#print axioms originalSource48K_skew_complex_gamma_covariance
#print axioms originalSource48K_skew_bracket_complex_gamma_covariance
#print axioms originalSource48K_lieDefect_gamma_commutator_zero
#print axioms originalSource48K_lieDefect_gamma_central
#print axioms lieBracket_via_W0C2A

end
end FCP.W0C2LieBracket
