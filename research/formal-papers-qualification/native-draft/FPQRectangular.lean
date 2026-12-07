import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQRectangular
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Tangential residual, with no assumption that the two frames have equal image. -/
theorem sylvester_residual (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E)
    (hJ : J.adjoint.comp J = 1) (hQ : Q.adjoint.comp Q = 1)
    (hA : A.adjoint = A) (hB : B.adjoint = B) :
    A.comp (J.adjoint.comp Q - 1) + (J.adjoint.comp Q - 1).comp B =
      J.adjoint.comp (Q.comp B - J.comp A) -
        (Q.comp B - J.comp A).adjoint.comp Q := by
  have hJx (x : E) : J.adjoint (J x) = x := by
    have h := congrArg (fun T : E →L[ℝ] E => T x) hJ
    exact h
  have hQx (x : E) : Q.adjoint (Q x) = x := by
    have h := congrArg (fun T : E →L[ℝ] E => T x) hQ
    exact h
  have hAdj : (Q.comp B - J.comp A).adjoint =
      B.comp Q.adjoint - A.comp J.adjoint := by
    rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hA, hB]
  rw [hAdj]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, map_sub, hJx, hQx]
  abel

/-- Normal residual, not requiring self-adjointness of either factor. -/
theorem perpendicular_residual (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E)
    (hJ : J.adjoint.comp J = 1) :
    (1 - J.comp J.adjoint).comp (Q.comp B) =
      (1 - J.comp J.adjoint).comp (Q.comp B - J.comp A) := by
  have hJx (x : E) : J.adjoint (J x) = x := by
    have h := congrArg (fun T : E →L[ℝ] E => T x) hJ
    exact h
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply, map_sub, hJx]
  abel

/-- Orthogonality of the two components of the frame perturbation. -/
theorem components_orthogonal (J Q : E →L[ℝ] F)
    (hJ : J.adjoint.comp J = 1) (x : E) :
    ⟪J (J.adjoint (Q x) - x), Q x - J (J.adjoint (Q x))⟫_ℝ = 0 := by
  have hJx (y : E) : J.adjoint (J y) = y := by
    have h := congrArg (fun T : E →L[ℝ] E => T y) hJ
    exact h
  rw [← J.adjoint_inner_right, map_sub, hJx, sub_self, inner_zero_right]

/-- Exact reconstruction of the difference by the two components. -/
theorem components_sum (J Q : E →L[ℝ] F) :
    J.comp (J.adjoint.comp Q - 1) + (1 - J.comp J.adjoint).comp Q = Q - J := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, map_sub]
  abel

#print axioms FPQRectangular.sylvester_residual
#print axioms FPQRectangular.perpendicular_residual
#print axioms FPQRectangular.components_orthogonal
#print axioms FPQRectangular.components_sum
end FPQRectangular
