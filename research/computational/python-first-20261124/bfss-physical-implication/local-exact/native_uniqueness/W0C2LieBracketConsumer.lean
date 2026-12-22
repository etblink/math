import W0C2LieBracket

/-! Independent consumer for the W0C2B3 gate: imports the candidate and restates its roots against the donors'
own definitions (W0C2A `originalSource48K_lieDefect`, LB1S `originalSource48BivectorK`). -/
set_option autoImplicit false

namespace FCP.W0C2LieBracketConsumer
open FCP.BFSSS1V0 FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector
open FCP.BFSSP3M4W0C2AOriginalBivectorLieDefectTraceBridge

theorem bracket (A B : Matrix Source48Label Source48Label ℝ) (hA : A.transpose = -A) :
    originalSource48BivectorK A * originalSource48BivectorK B -
      originalSource48BivectorK B * originalSource48BivectorK A =
      originalSource48BivectorK (A * B - B * A) :=
  FCP.W0C2LieBracket.originalSource48K_lieBracket A B hA

theorem defect_zero (A B : Matrix Source48Label Source48Label ℝ) (hA : A.transpose = -A) :
    originalSource48K_lieDefect A B = 0 :=
  FCP.W0C2LieBracket.originalSource48K_lieDefect_eq_zero A B hA

theorem defect_central (A B : Matrix Source48Label Source48Label ℝ) (hA : A.transpose = -A)
    (hB : B.transpose = -B) (k : Source48Label) :
    Commute (originalSource48K_lieDefect A B) (sourceNormalizedGamma k) :=
  FCP.W0C2LieBracket.originalSource48K_lieDefect_gamma_central A B hA hB k

/-- Source-true control: the zero matrix is skew, and the bracket specialises to `[K 0, K B] = K 0`. -/
theorem control_zero (B : Matrix Source48Label Source48Label ℝ) :
    originalSource48BivectorK 0 * originalSource48BivectorK B -
      originalSource48BivectorK B * originalSource48BivectorK 0 =
      originalSource48BivectorK (0 * B - B * 0) :=
  bracket 0 B (by rw [Matrix.transpose_zero, neg_zero])

#print axioms bracket
#print axioms defect_zero
#print axioms defect_central
#print axioms control_zero

end FCP.W0C2LieBracketConsumer
