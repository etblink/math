import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HAGenericExponential

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HAIndependent
noncomputable section
open FCP.BFSSP3AuxHardyG18HA
open scoped BigOperators

/-- Independent abstract continuous-linear-map consumer. No physical
carrier specialization is claimed in this gate. -/
theorem finiteOperatorConjugation (H ι : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [Fintype ι] [DecidableEq ι]
    (K : H →L[ℂ] H) (g : ι → (H →L[ℂ] H))
    (C : Matrix ι ι ℂ)
    (h : ∀ q, K * g q - g q * K = ∑ p : ι, C p q • g p)
    (V : H →L[ℂ] H) (hv : NormedSpace.exp K * V = 1)
    (q : ι) :
    NormedSpace.exp K * g q * V =
      ∑ p : ι, (NormedSpace.exp C) p q • g p := by
  rw [finite_exponential_intertwine_op K g C h q, mul_assoc, hv, mul_one]

#print axioms finiteOperatorConjugation
end
end FCP.BFSSP3AuxHardyG18HAIndependent
