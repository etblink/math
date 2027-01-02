import NativeClosedGraph
namespace FCP.BMNMassCov
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open scoped BigOperators
variable {I H : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem orthogonal_column_energy (S : Matrix I I ℝ) (hS : S * S.transpose = 1) (y : I → H) :
    (∑ a, ‖∑ n, S n a • y n‖ ^ 2) = ∑ n, ‖y n‖ ^ 2 := by
  have hrows (n k : I) : (∑ a, S n a * S k a) = if n = k then 1 else 0 := by
    have he := congrArg (fun M : Matrix I I ℝ => M n k) hS
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using he
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, (∑ a, S n a * S k a) * inner ℝ (y k) (y n) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [hrows, ite_mul, one_mul, zero_mul]
      simp

variable {N : ℕ}
def outputEnergy (p : MassGraphCarrier N) : ℝ := ∑ a : SpinIndex, ‖p.2 a‖ ^ 2

theorem nativeGraphPullback_energy (S : GammaMatrix) (hS : S * S.transpose = 1)
    (V : FullL2 N ≃ₗᵢ[ℂ] FullL2 N) (p : MassGraphCarrier N) :
    outputEnergy (nativeGraphPullback S V p) = outputEnergy p := by
  let : InnerProductSpace ℝ (FullL2 N) := InnerProductSpace.rclikeToReal ℂ (FullL2 N)
  unfold outputEnergy nativeGraphPullback
  simp only [Complex.coe_smul]
  rw [orthogonal_column_energy S hS]
  simp only [LinearIsometryEquiv.norm_map]

#print axioms orthogonal_column_energy
#print axioms nativeGraphPullback_energy
end
end FCP.BMNMassCov
