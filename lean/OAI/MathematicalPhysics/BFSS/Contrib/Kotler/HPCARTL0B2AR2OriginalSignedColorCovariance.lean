import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG0B1NativeDetOne

/-!
ART-L0B2A R2: signed three-index epsilon contraction on the original
G3A adjoint color matrix. Reuse qualified IBI determinant +1.
Only scalar color algebra here; no Fock sums or physical operator.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B2AR2
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSIBIG0B1NativeDetOne

/-- Coefficient-independent 3-by-3 determinant identity in the
original signed Pauli epsilon convention. -/
theorem epsilonTriple_eq_det
    (R : Matrix (Fin 3) (Fin 3) ℝ) (A B C : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      FCP.BFSSSU2.epsilon3 a b c * R a A * R b B * R c C) =
      R.det * FCP.BFSSSU2.epsilon3 A B C := by
  fin_cases A <;> fin_cases B <;> fin_cases C <;>
    simp [Fin.sum_univ_three, FCP.BFSSSU2.epsilon3, Matrix.det_fin_three] <;>
    ring

#print axioms epsilonTriple_eq_det

/-- Genuine original G3A input-column/output-row orientation. -/
theorem originalAdjoint_epsilonTriple (g : GaugeGroup 2)
    (A B C : ColorIndex 2) :
    (∑ a : ColorIndex 2, ∑ b : ColorIndex 2, ∑ c : ColorIndex 2,
      FCP.BFSSSU2.epsilon3 a b c *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g a A *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g b B *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g c C) =
      FCP.BFSSSU2.epsilon3 A B C := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    FCP.BFSSSU2GaugeG3A.adjointColorMatrix g
  have hd : R.det = 1 := originalAdjointColorMatrix_det_one g
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    FCP.BFSSSU2.epsilon3 a b c * R a A * R b B * R c C) =
      FCP.BFSSSU2.epsilon3 A B C
  calc
    _ = R.det * FCP.BFSSSU2.epsilon3 A B C :=
      epsilonTriple_eq_det R A B C
    _ = 1 * FCP.BFSSSU2.epsilon3 A B C :=
      congrArg (fun x : ℝ => x * FCP.BFSSSU2.epsilon3 A B C) hd
    _ = FCP.BFSSSU2.epsilon3 A B C := one_mul _

#print axioms originalAdjoint_epsilonTriple

end
end FCP.BFSSHPCARTL0B2AR2
