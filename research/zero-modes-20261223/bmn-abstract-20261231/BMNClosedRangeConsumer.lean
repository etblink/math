import BMNClosedRange

/-! Compose the closed-range and adjoint lemmas without having to supply
an orthogonal-projection instance at the use site. -/
set_option autoImplicit false
namespace FCP.BMNClosedRange
noncomputable section

variable {O E : Type*} [NormedAddCommGroup O] [InnerProductSpace ℂ O]
  [CompleteSpace O] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An adjoint-domain vector has a kernel approximant with error bounded
by the residual divided by the lower bound on the original operator. -/
theorem kernel_approximation (B : O →ₗ.[ℂ] E) (hd : Dense (B.domain : Set O))
    (hc : B.IsClosed)
    (g : ℝ) (hg : 0 < g)
    (hB : ∀ y : B.domain, g * ‖(y : O)‖ ≤ ‖B y‖)
    (x : B.adjoint.domain) :
    ∃ k : B.adjoint.ker, g * ‖(x : E) - (k : E)‖ ≤ ‖B.adjoint x‖ := by
  let R := LinearMap.range B.toFun
  have hclosed : IsClosed (R : Set E) := range_closed B hc g hg hB
  let _ : CompleteSpace R := hclosed.completeSpace_coe
  have hgap := adjoint_projection_gap B hd g hg hB x
  let p := Rᗮ.starProjection (x : E)
  have hp : p ∈ Rᗮ := Rᗮ.starProjection_apply_mem _
  have hk : p ∈ B.adjoint.ker := by
    rw [← range_orthogonal_eq_ker B hd]
    exact hp
  refine ⟨⟨p,hk⟩, ?_⟩
  change g * ‖(x : E) - p‖ ≤ ‖B.adjoint x‖
  have hsum := R.starProjection_add_starProjection_orthogonal (x : E)
  change R.starProjection (x : E) + p = (x : E) at hsum
  have he : (x : E) - p = R.starProjection (x : E) := by
    calc
      (x : E) - p = (R.starProjection (x : E) + p) - p := congrArg (fun y : E => y-p) hsum.symm
      _ = _ := add_sub_cancel_right _ _
  rw [he]
  exact hgap

end
end FCP.BMNClosedRange

#print axioms FCP.BMNClosedRange.kernel_approximation
