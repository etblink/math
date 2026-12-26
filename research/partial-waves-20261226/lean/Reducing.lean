import ReducedSpectrum

/-! LOCAL CANDIDATE, not qualified. Obligation W1. Mathlib only.

The vectors killed by a family of bounded operators that commute with a self-adjoint `H` reduce `H`. And a criterion with one square root `A` of `H`: approximate pairs `A u ≈ g`, `A g ≈ E u` with `u` in the subspace exclude a bounded inverse of `H - E` there. -/
set_option autoImplicit false

namespace FCP.Reducing
noncomputable section
open FCP.ReducedSpectrum LinearPMap
variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The vectors killed by all `T i`. -/
def joint (T : ι → K →L[ℂ] K) : Submodule ℂ K where
  carrier := {v | ∀ i, T i v = 0}
  zero_mem' := fun i => map_zero _
  add_mem' := fun {a b} ha hb i => by rw [_root_.map_add, ha i, hb i, add_zero]
  smul_mem' := fun c v hv i => by rw [_root_.map_smul, hv i, smul_zero]

theorem mem_joint {T : ι → K →L[ℂ] K} {v : K} : v ∈ joint T ↔ ∀ i, T i v = 0 := Iff.rfl

theorem joint_closed (T : ι → K →L[ℂ] K) : IsClosed (joint T : Set K) := by
  have : (joint T : Set K) = ⋂ i, {v | T i v = 0} := by ext v; simp [mem_joint]
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq (T i).continuous continuous_const

variable [CompleteSpace K]

/-- The orthogonal projection onto them. -/
def jointProj (T : ι → K →L[ℂ] K) : K →L[ℂ] K :=
  haveI : CompleteSpace (joint T) := (joint_closed T).isComplete.completeSpace_coe
  (joint T).starProjection

theorem jointProj_eq_self (T : ι → K →L[ℂ] K) (v : K) : jointProj T v = v ↔ v ∈ joint T := by
  have : CompleteSpace (joint T) := (joint_closed T).isComplete.completeSpace_coe
  exact Submodule.starProjection_eq_self_iff

theorem jointProj_mem (T : ι → K →L[ℂ] K) (v : K) : jointProj T v ∈ joint T := by
  have : CompleteSpace (joint T) := (joint_closed T).isComplete.completeSpace_coe
  exact Submodule.starProjection_apply_mem _ _

theorem jointProj_idem (T : ι → K →L[ℂ] K) (v : K) : jointProj T (jointProj T v) = jointProj T v := (jointProj_eq_self T _).mpr (jointProj_mem T v)

theorem jointProj_symm (T : ι → K →L[ℂ] K) (v w : K) : ⟪jointProj T v, w⟫ = ⟪v, jointProj T w⟫ := by
  have : CompleteSpace (joint T) := (joint_closed T).isComplete.completeSpace_coe
  exact Submodule.inner_starProjection_left_eq_right _ _ _

theorem jointProj_unique (T : ι → K →L[ℂ] K) {a b : K} (ha : a ∈ joint T) (hb : ∀ w ∈ joint T, ⟪b, w⟫ = 0) : jointProj T (a + b) = a := by
  have h1 : jointProj T b = 0 := by
    have h2 : ⟪jointProj T b, jointProj T b⟫ = 0 := by rw [jointProj_symm, jointProj_idem]; exact hb _ (jointProj_mem T b)
    exact inner_self_eq_zero.mp h2
  rw [_root_.map_add, h1, add_zero, (jointProj_eq_self T a).mpr ha]

/-- **The joint kernel reduces `H`.** -/
theorem commutes_joint {H : K →ₗ.[ℂ] K} (hH : IsSelfAdjoint H) {T : ι → K →L[ℂ] K} (hT : ∀ i, Commutes H (T i)) : Commutes H (jointProj T) := by
  obtain ⟨B, b1, b2⟩ := nonreal hH (z := Complex.I) (by simp)
  obtain ⟨B', c1, c2⟩ := nonreal hH (z := -Complex.I) (by simp)
  have comm : ∀ (z : ℂ) (R : K →L[ℂ] K), (∀ y, ∃ u : H.domain, (u : K) = R y ∧ H u - z • (u : K) = y) → (∀ u : H.domain, R (H u - z • (u : K)) = u) → ∀ v ∈ joint T, R v ∈ joint T := fun z R h1 h2 v hv i => by
    obtain ⟨u, hu, hy⟩ := h1 v
    obtain ⟨w, hw, hw'⟩ := hT i u
    have h3 := h2 w
    rw [hw, hw', ← _root_.map_smul, ← _root_.map_sub, hy, hv i, _root_.map_zero] at h3
    rw [← hu]; exact h3.symm
  have adj : ∀ y w, ⟪B y, w⟫ = ⟪y, B' w⟫ := fun y w => by
    obtain ⟨u, hu, hy⟩ := b1 y
    obtain ⟨v, hv, hw⟩ := c1 w
    rw [← hu, ← hv]
    conv_lhs => rw [← hw]
    conv_rhs => rw [← hy]
    rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, symm_of_selfAdjoint hH u v, Complex.conj_I]
  intro u
  set y := H u - Complex.I • (u : K) with hy
  have h1 : B y = u := b2 u
  have h2 : jointProj T (B y) = B (jointProj T y) := by
    conv_lhs => rw [show y = jointProj T y + (y - jointProj T y) by abel, _root_.map_add]
    refine jointProj_unique T (comm _ B b1 b2 _ (jointProj_mem T y)) fun w hw => ?_
    have h3 := comm _ B' c1 c2 w hw
    rw [adj, inner_sub_left, jointProj_symm, (jointProj_eq_self T _).mpr h3, sub_self]
  obtain ⟨v, hv, hv'⟩ := b1 (jointProj T y)
  refine ⟨v, by rw [hv, ← h2, h1], ?_⟩
  have h4 : H v = jointProj T y + Complex.I • (v : K) := by rw [← hv', sub_add_cancel]
  rw [h4, hv, ← h2, h1, hy, _root_.map_sub, _root_.map_smul, sub_add_cancel]

omit [CompleteSpace K] in
/-- **Criterion.** `H = A²`, `E ≥ 0`. If there are `u ≠ 0` with the property `P` and `g` with `A u - g` and `A g - E u` as small as wanted relative to `u`, then `H - E` has no bounded inverse on `P`. -/
theorem not_regular {A H : K →ₗ.[ℂ] K} (hs : ∀ x y : A.domain, ⟪A x, (y : K)⟫ = ⟪(x : K), A y⟫) (hAH : ∀ φ : H.domain, ∃ a b : A.domain, (a : K) = φ ∧ (b : K) = A a ∧ A b = H φ) {P : K → Prop} {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ δ > 0, ∃ u g : A.domain, P u ∧ (u : K) ≠ 0 ∧ ‖A u - g‖ ≤ δ * ‖(u : K)‖ ∧ ‖A g - (E : ℂ) • (u : K)‖ ≤ δ * ‖(u : K)‖) : ¬ RegularOn H P E := by
  rintro ⟨c, hc, hb, hs'⟩
  set D := c⁻¹ + 1 + E * c⁻¹ ^ 2 with hD
  have hDp : 0 < D := by positivity
  obtain ⟨u, g, hu, h0, h1, h2⟩ := h (1 / (4 * D)) (by positivity)
  obtain ⟨φ, hφ, hφ'⟩ := hs' u hu
  obtain ⟨a, b, ha, hba, hbb⟩ := hAH φ
  set n := ‖(u : K)‖
  have hn : 0 < n := norm_pos_iff.mpr h0
  have b1 : ‖(a : K)‖ ≤ c⁻¹ * n := by
    have := hb φ hφ
    rw [hφ', ← ha] at this
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact this
  have hH : H φ = (u : K) + (E : ℂ) • (a : K) := by rw [← hφ', ha, sub_add_cancel]
  -- the size of `A φ`
  have b2 : ‖(b : K)‖ ^ 2 ≤ n ^ 2 * (c⁻¹ + E * c⁻¹ ^ 2) := by
    have e1 : ((‖(b : K)‖ ^ 2 : ℝ) : ℂ) = ⟪(a : K), (u : K) + (E : ℂ) • (a : K)⟫ := by
      rw [← hH, ← hbb, ← hs a b, ← hba]
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (b : K)
      rw [this]; push_cast; rfl
    have e2 : ‖(b : K)‖ ^ 2 ≤ ‖(a : K)‖ * n + E * ‖(a : K)‖ ^ 2 := by
      have e3 : ‖(b : K)‖ ^ 2 = ‖((‖(b : K)‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [e3, e1, inner_add_right, inner_smul_right]
      refine (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE, sq]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hE
    have e4 : ‖(a : K)‖ ^ 2 ≤ (c⁻¹ * n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
    calc _ ≤ _ := e2
      _ ≤ (c⁻¹ * n) * n + E * (c⁻¹ * n) ^ 2 := by gcongr
      _ = _ := by ring
  have b3 : ‖(b : K)‖ ≤ D * n := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine b2.trans ?_
    have : c⁻¹ + E * c⁻¹ ^ 2 ≤ D ^ 2 := by
      have t : 0 ≤ c⁻¹ + E * c⁻¹ ^ 2 := by positivity
      have : D = (c⁻¹ + E * c⁻¹ ^ 2) + 1 := by rw [hD]; ring
      rw [this]; nlinarith
    rw [mul_pow, mul_comm (D ^ 2)]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have b4 : ‖(a : K)‖ ≤ D * n := b1.trans (mul_le_mul_of_nonneg_right (by rw [hD]; nlinarith [mul_nonneg hE (sq_nonneg c⁻¹)]) hn.le)
  -- the identity
  have key : ((n ^ 2 : ℝ) : ℂ) = ⟪A u - g, (b : K)⟫ + ⟪A g - (E : ℂ) • (u : K), (a : K)⟫ := by
    have e1 : ((n ^ 2 : ℝ) : ℂ) = ⟪(u : K), (u : K)⟫ := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u : K)
      rw [this]; push_cast; rfl
    have e2 : (u : K) = A b - (E : ℂ) • (a : K) := by rw [hbb, hH, add_sub_cancel_right]
    have e3 : ⟪(u : K), (u : K)⟫ = ⟪(u : K), A b⟫ - (E : ℂ) * ⟪(u : K), (a : K)⟫ := by
      rw [← inner_smul_right, ← inner_sub_right, ← e2]
    rw [e1, e3, inner_sub_left, inner_sub_left, inner_smul_left, ← hs u b, hs g a, ← hba, Complex.conj_ofReal]
    ring
  have : n ^ 2 ≤ n ^ 2 / 2 := by
    calc n ^ 2 = ‖((n ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ‖A u - g‖ * ‖(b : K)‖ + ‖A g - (E : ℂ) • (u : K)‖ * ‖(a : K)‖ := by
        rw [key]; exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ (1 / (4 * D) * n) * (D * n) + (1 / (4 * D) * n) * (D * n) := by gcongr
      _ = n ^ 2 / 2 := by field_simp; ring
  nlinarith [sq_pos_of_pos hn]

/-! ### Linear combinations, and energies where the whole operator is regular. -/

omit [CompleteSpace K] in
theorem commutes_iff_graph {H : K →ₗ.[ℂ] K} {P : K →L[ℂ] K} : Commutes H P ↔ ∀ u : H.domain, ((P u, P (H u)) : K × K) ∈ H.graph :=
  forall_congr' fun u => by rw [LinearPMap.mem_graph_iff]

omit [CompleteSpace K] in
/-- Linear combinations of operators that commute with `H` commute with `H`. -/
theorem commutes_sum {H : K →ₗ.[ℂ] K} {n : ℕ} (c : Fin n → ℂ) {T : Fin n → K →L[ℂ] K} (hT : ∀ j, Commutes H (T j)) : Commutes H (∑ j, c j • T j) := by
  rw [commutes_iff_graph]
  intro u
  have h1 : (((∑ j, c j • T j) (u : K), (∑ j, c j • T j) (H u)) : K × K) = ∑ j, c j • ((T j u, T j (H u)) : K × K) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, _root_.sum_apply]; rfl
    · rw [Prod.snd_sum]; change (∑ j, c j • T j) (H u) = _; rw [_root_.sum_apply]; rfl
  rw [h1]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (commutes_iff_graph.mp (hT j) u)

omit [CompleteSpace K] in
/-- If `H - E` is bounded below and onto, so is its part on the vectors fixed by a commuting idempotent. -/
theorem regular_part {H : K →ₗ.[ℂ] K} {P : K →L[ℂ] K} (hid : ∀ v, P (P v) = P v) (hP : Commutes H P) {E : ℝ}
    (h : ∃ c > 0, (∀ u : H.domain, c * ‖(u : K)‖ ≤ ‖H u - (E : ℂ) • (u : K)‖) ∧ ∀ y, ∃ u : H.domain, H u - (E : ℂ) • (u : K) = y) : RegularOn H (fun v => P v = v) E := by
  obtain ⟨c, hc, hb, hs⟩ := h
  refine ⟨c, hc, fun u _ => hb u, fun y hy => ?_⟩
  obtain ⟨u, hu⟩ := hs y
  obtain ⟨v, h1, h2⟩ := hP u
  refine ⟨v, by change P v = v; rw [h1, hid], ?_⟩
  rw [h2, h1, ← _root_.map_smul, ← _root_.map_sub, hu]; exact hy

#print axioms commutes_joint
#print axioms not_regular
#print axioms commutes_sum
#print axioms regular_part
end
end FCP.Reducing
