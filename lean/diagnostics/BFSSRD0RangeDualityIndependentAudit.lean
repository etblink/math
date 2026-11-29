import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD0RangeDuality

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSRD0Independent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Independent strict-threshold consumer: a nonzero actual domain member,
not a weak solution or a vector in an auxiliary space. -/
theorem nonzeroKernelFromStrictRangeBound (H : E →ₗ.[ℂ] E)
    (hH : IsSelfAdjoint H) (psi : E) (hpsi : ‖psi‖ = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hb : ∀ u : H.domain, ‖inner ℂ psi (H u)‖ ^ 2 ≤ c * ‖H u‖ ^ 2) :
    ∃ k : H.domain, (k : E) ≠ 0 ∧ H k = 0 := by
  obtain ⟨k, hk, hnorm⟩ := FCP.BFSSRD0.kernel_member_of_range_pairing H hH psi hpsi c hc hb
  refine ⟨k, ?_, hk⟩
  intro hz
  rw [hz, norm_zero] at hnorm
  norm_num at hnorm
  linarith

#print axioms nonzeroKernelFromStrictRangeBound

end FCP.BFSSRD0Independent
