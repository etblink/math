import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- FPQ-1F DRAFT: source-reviewed, NOT elaborated or qualified.
   Copy into an isolated pinned checkout for the proposed consumer test.
   No BFSS/PaperLib import. -/
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarCore

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The algebraic core, without norm attainment or positivity hidden in a definition. -/
theorem sylvester_pair_bound [CompleteSpace E]
    (A B X : E →L[ℝ] E) {a b s : ℝ} (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : 0 ≤ s)
    (hXu : X v = s • u) (hXadj : X.adjoint u = s • v)
    (hA : a ≤ ⟪u, A u⟫_ℝ) (hB : b ≤ ⟪v, B v⟫_ℝ) :
    (a + b) * s ≤ ‖A.comp X + X.comp B‖ := by
  let D : E →L[ℝ] E := A.comp X + X.comp B
  have hD : ⟪u, D v⟫_ℝ = s * (⟪u, A u⟫_ℝ + ⟪v, B v⟫_ℝ) := by
    change ⟪u, A (X v) + X (B v)⟫_ℝ = _
    rw [inner_add_right, hXu, map_smul, real_inner_smul_right,
      ← X.adjoint_inner_left (B v) u, hXadj, real_inner_smul_left]
    ring
  calc
    (a + b) * s ≤ s * (⟪u, A u⟫_ℝ + ⟪v, B v⟫_ℝ) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hA hB) hs
      simpa [mul_comm] using h
    _ = ⟪u, D v⟫_ℝ := hD.symm
    _ ≤ ‖u‖ * ‖D v‖ := real_inner_le_norm _ _
    _ ≤ ‖D‖ := by simpa [hu, hv] using D.le_opNorm v

/-- Full finite-dimensional coercivity; the maximizing pair is constructed. -/
theorem sylvester_lower_bound [FiniteDimensional ℝ E] [CompleteSpace E]
    (A B X : E →L[ℝ] E) {a b : ℝ}
    (hA : ∀ u : E, ‖u‖ = 1 → a ≤ ⟪u, A u⟫_ℝ)
    (hB : ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v, B v⟫_ℝ) :
    (a + b) * ‖X‖ ≤ ‖A.comp X + X.comp B‖ := by
  by_cases hs : ‖X‖ = 0
  · simpa [hs] using (norm_nonneg (A.comp X + X.comp B))
  have hspos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
  obtain ⟨v, hv, hmax⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_isMaxOn
      ⟨0, by simp⟩ X.continuous.norm.continuousOn
  have hvle : ‖v‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have hle : ‖X‖ ≤ ‖X v‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro w hw
    apply hmax
    simp [Metric.mem_closedBall, dist_zero_right, hw]
  have hbnd := X.le_opNorm v
  have hv1 : ‖v‖ = 1 := by
    apply le_antisymm hvle
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hspos
    linarith
  have hvnorm : ‖X v‖ = ‖X‖ := le_antisymm (by simpa [hv1] using hbnd) hle
  let u : E := ‖X‖⁻¹ • X v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), hvnorm]
    exact inv_mul_cancel₀ hs
  have hXu : X v = ‖X‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hAdjNorm : ‖X.adjoint‖ = ‖X‖ := LinearIsometryEquiv.norm_map _ X
  have htarget : ‖‖X‖ • v‖ = ‖X‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos, hv1, mul_one]
  have hw : ‖X.adjoint u‖ ≤ ‖‖X‖ • v‖ := by
    simpa [hAdjNorm, hu, htarget] using X.adjoint.le_opNorm u
  have hwInner : ⟪X.adjoint u, ‖X‖ • v⟫_ℝ = ‖‖X‖ • v‖ ^ 2 := by
    rw [real_inner_smul_right, X.adjoint_inner_left, hXu,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, htarget]
    ring
  have hXadj : X.adjoint u = ‖X‖ • v := by
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) hw
    simpa using hwInner
  exact sylvester_pair_bound A B X u v hu hv1 (norm_nonneg _) hXu hXadj
    (hA u hu) (hB v hv1)

/-- Pythagorean operator bound for orthogonal pointwise components. -/
theorem orthogonal_sum_bound (L R : E →L[ℝ] F) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hL : ‖L‖ ≤ c) (hR : ‖R‖ ≤ d)
    (horth : ∀ v : E, ⟪L v, R v⟫_ℝ = 0) :
    ‖L + R‖ ≤ Real.sqrt (c ^ 2 + d ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro v hv
  have hLv : ‖L v‖ ≤ c := by simpa [hv] using L.le_of_opNorm_le hL v
  have hRv : ‖R v‖ ≤ d := by simpa [hv] using R.le_of_opNorm_le hR v
  have hLs : ‖L v‖ ^ 2 ≤ c ^ 2 := (sq_le_sq₀ (norm_nonneg _) hc).2 hLv
  have hRs : ‖R v‖ ^ 2 ≤ d ^ 2 := (sq_le_sq₀ (norm_nonneg _) hd).2 hRv
  change ‖L v + R v‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (horth v),
    Real.sq_sqrt (add_nonneg (sq_nonneg c) (sq_nonneg d))]
  exact add_le_add hLs hRs

theorem polar_gap_constant : 16 * ((1 / 6 : ℝ) ^ 2 + (2 / 13 : ℝ) ^ 2) < 1 := by
  norm_num

#print axioms FPQPolarCore.sylvester_pair_bound
#print axioms FPQPolarCore.sylvester_lower_bound
#print axioms FPQPolarCore.orthogonal_sum_bound
#print axioms FPQPolarCore.polar_gap_constant

end FPQPolarCore
