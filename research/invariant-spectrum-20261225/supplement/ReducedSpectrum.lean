import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! SUPPLEMENT to the review of the invariant spectrum. Mathlib only; not part of the candidate, not qualified.

A self-adjoint operator `H`, an idempotent symmetric bounded `P` that commutes with `H`. The part of `H` on the vectors fixed by `P` is self-adjoint. Its spectrum, as a set of complex numbers, is described by `RegularOn`, the predicate of the candidate. -/
set_option autoImplicit false

namespace FCP.ReducedSpectrum
noncomputable section
open LinearPMap
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `z` is in the resolvent set of `A`: `A - z` has an everywhere defined bounded two-sided inverse. This is the usual definition for unbounded operators. -/
def InResolventSet (A : K →ₗ.[ℂ] K) (z : ℂ) : Prop :=
  ∃ B : K →L[ℂ] K, (∀ y, ∃ u : A.domain, (u : K) = B y ∧ A u - z • (u : K) = y) ∧ ∀ u : A.domain, B (A u - z • (u : K)) = u

/-- The spectrum, as a set of complex numbers. -/
def spectrumSet (A : K →ₗ.[ℂ] K) : Set ℂ := {z | ¬ InResolventSet A z}

/-- Bounded below and onto. -/
def BoundedBelowOnto (A : K →ₗ.[ℂ] K) (z : ℂ) : Prop :=
  ∃ c > 0, (∀ u : A.domain, c * ‖(u : K)‖ ≤ ‖A u - z • (u : K)‖) ∧ ∀ y, ∃ u : A.domain, A u - z • (u : K) = y

theorem inResolventSet_iff (A : K →ₗ.[ℂ] K) (z : ℂ) : InResolventSet A z ↔ BoundedBelowOnto A z := by
  constructor
  · rintro ⟨B, h1, h2⟩
    refine ⟨(‖B‖ + 1)⁻¹, by positivity, fun u => ?_, fun y => (h1 y).imp fun _ h => h.2⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ‖(u : K)‖ = ‖B (A u - z • (u : K))‖ := by rw [h2]
      _ ≤ ‖B‖ * ‖A u - z • (u : K)‖ := B.le_opNorm _
      _ ≤ _ := by gcongr; linarith
  · rintro ⟨c, hc, hb, hs⟩
    let T : A.domain →ₗ[ℂ] K := A.toFun - z • A.domain.subtype
    have hT : ∀ u, T u = A u - z • (u : K) := fun u => rfl
    have hker : ∀ u : A.domain, T u = 0 → u = 0 := fun u hu => by
      have := hb u
      rw [← hT, hu, norm_zero] at this
      have h0 : ‖(u : K)‖ = 0 := le_antisymm (by by_contra h; push Not at h; nlinarith) (norm_nonneg _)
      exact Subtype.ext (norm_eq_zero.mp h0)
    have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr hker
    let e : A.domain ≃ₗ[ℂ] K := LinearEquiv.ofBijective T ⟨hinj, hs⟩
    have he : ∀ y, T (e.symm y) = y := fun y => e.apply_symm_apply y
    let B : K →L[ℂ] K := (A.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous c⁻¹ fun y => by
      have h := hb (e.symm y)
      rw [← hT, he] at h
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact h
    have hB : ∀ y, B y = ((e.symm y : A.domain) : K) := fun y => rfl
    refine ⟨B, fun y => ⟨e.symm y, (hB y).symm, he y⟩, fun u => ?_⟩
    rw [hB, ← hT]
    exact congrArg Subtype.val (e.symm_apply_apply u)

section Complete
variable [CompleteSpace K]

/-- A self-adjoint operator is symmetric. -/
theorem symm_of_selfAdjoint {A : K →ₗ.[ℂ] K} (hA : IsSelfAdjoint A) (u v : A.domain) : ⟪A u, (v : K)⟫ = ⟪(u : K), A v⟫ := by
  have h := adjoint_isFormalAdjoint hA.dense_domain
  rw [isSelfAdjoint_def.mp hA] at h
  exact h u v

/-- Membership in the domain from the weak equation. -/
theorem mem_of_weak {A : K →ₗ.[ℂ] K} (hA : IsSelfAdjoint A) {y w : K} (h : ∀ u : A.domain, ⟪w, (u : K)⟫ = ⟪y, A u⟫) : ∃ v : A.domain, (v : K) = y ∧ A v = w := by
  have h1 : y ∈ A†.domain := mem_adjoint_domain_of_exists y ⟨w, h⟩
  have h2 : A† ⟨y, h1⟩ = w := adjoint_apply_eq hA.dense_domain ⟨y, h1⟩ h
  have h3 : ((y, w) : K × K) ∈ A†.graph := by
    rw [LinearPMap.mem_graph_iff]; exact ⟨⟨y, h1⟩, rfl, h2⟩
  rw [isSelfAdjoint_def.mp hA, LinearPMap.mem_graph_iff] at h3
  exact h3

/-- Non-real numbers are in the resolvent set of a self-adjoint operator. -/
theorem nonreal {A : K →ₗ.[ℂ] K} (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) : InResolventSet A z := by
  rw [inResolventSet_iff]
  have key : ∀ (w : ℂ) (u : A.domain), |w.im| * ‖(u : K)‖ ≤ ‖A u - w • (u : K)‖ := fun w u => by
    by_cases h0 : ‖(u : K)‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    have hp : 0 < ‖(u : K)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hr : (⟪(u : K), A u⟫).im = 0 := by
      have h1 := symm_of_selfAdjoint hA u u
      have h2 := inner_conj_symm (𝕜 := ℂ) (u : K) (A u)
      rw [h1] at h2
      exact Complex.conj_eq_iff_im.mp h2
    have h1 : (⟪(u : K), A u - w • (u : K)⟫).im = -(w.im * ‖(u : K)‖ ^ 2) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, hr]
      have : w * ((‖(u : K)‖ : ℂ)) ^ 2 = w * ((‖(u : K)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      erw [this]
      rw [Complex.im_mul_ofReal]; ring
    have h2 : |w.im| * ‖(u : K)‖ ^ 2 ≤ ‖(u : K)‖ * ‖A u - w • (u : K)‖ := by
      calc |w.im| * ‖(u : K)‖ ^ 2 = |(⟪(u : K), A u - w • (u : K)⟫).im| := by rw [h1, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖(u : K)‖)]
        _ ≤ ‖⟪(u : K), A u - w • (u : K)⟫‖ := Complex.abs_im_le_norm _
        _ ≤ _ := norm_inner_le_norm _ _
    refine le_of_mul_le_mul_right ?_ hp
    nlinarith
  refine ⟨|z.im|, abs_pos.mpr hz, key z, ?_⟩
  let T : A.domain →ₗ[ℂ] K := A.toFun - z • A.domain.subtype
  have hT : ∀ u, T u = A u - z • (u : K) := fun u => rfl
  have hclosed : IsClosed (LinearMap.range T : Set K) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hy
    choose u hu using fun n => LinearMap.mem_range.mp (hs n)
    have hc : CauchySeq fun n => ((u n : A.domain) : K) := by
      have h1 := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h1 (|z.im| * ε) (mul_pos (abs_pos.mpr hz) hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h2 := hN m hm n hn
      have h3 := key z (u m - u n)
      rw [← hT, _root_.map_sub, hu, hu] at h3
      rw [dist_eq_norm] at h2 ⊢
      exact lt_of_mul_lt_mul_left (h3.trans_lt h2) (abs_nonneg _)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    have hAu : Filter.Tendsto (fun n => A (u n)) Filter.atTop (nhds (y + z • x)) := by
      have : (fun n => A (u n)) = fun n => s n + z • ((u n : A.domain) : K) := funext fun n => by rw [← hu, hT, sub_add_cancel]
      rw [this]; exact hlim.add (hx.const_smul z)
    have hg : ((x, y + z • x) : K × K) ∈ A.graph :=
      hA.isClosed.mem_of_tendsto (hx.prodMk_nhds hAu) (Filter.Eventually.of_forall fun n => A.mem_graph (u n))
    obtain ⟨v, hv, hAv⟩ := (LinearPMap.mem_graph_iff A).mp hg
    refine ⟨v, ?_⟩
    rw [hT, hAv, hv]; simp
  have hbot : (LinearMap.range T)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h1 : ∀ u : A.domain, ⟪(starRingEnd ℂ z) • y, (u : K)⟫ = ⟪y, A u⟫ := fun u => by
      have h2 := Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self T u) hy
      rw [hT, inner_sub_right, inner_smul_right, sub_eq_zero] at h2
      rw [inner_smul_left, Complex.conj_conj, h2]
    obtain ⟨v, hv, hAv⟩ := mem_of_weak hA h1
    have h3 := key (starRingEnd ℂ z) v
    rw [hAv, hv, sub_self, norm_zero, Complex.conj_im, abs_neg] at h3
    exact norm_eq_zero.mp (le_antisymm (by by_contra h; push Not at h; have := abs_pos.mpr hz; nlinarith) (norm_nonneg _))
  have : CompleteSpace (LinearMap.range T) := hclosed.isComplete.completeSpace_coe
  have htop : LinearMap.range T = ⊤ := (Submodule.orthogonal_eq_bot_iff).mp hbot
  intro y
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp htop y
  exact ⟨u, hu⟩
end Complete

/-! ### The part on the fixed vectors. -/

/-- The vectors fixed by `P`. -/
def fixed (P : K →L[ℂ] K) : Submodule ℂ K where
  carrier := {v | P v = v}
  zero_mem' := map_zero P
  add_mem' := fun {a b} ha hb => by change P (a + b) = a + b; rw [_root_.map_add, show P a = a from ha, show P b = b from hb]
  smul_mem' := fun c v hv => by change P (c • v) = c • v; rw [_root_.map_smul, show P v = v from hv]

theorem mem_fixed {P : K →L[ℂ] K} {v : K} : v ∈ fixed P ↔ P v = v := Iff.rfl

theorem fixed_closed (P : K →L[ℂ] K) : IsClosed (fixed P : Set K) := isClosed_eq P.continuous continuous_id

/-- `P` carries the graph of `H` into itself. -/
def Commutes (H : K →ₗ.[ℂ] K) (P : K →L[ℂ] K) : Prop := ∀ u : H.domain, ∃ v : H.domain, (v : K) = P u ∧ H v = P (H u)

theorem Commutes.apply_fixed {H : K →ₗ.[ℂ] K} {P : K →L[ℂ] K} (h : Commutes H P) (u : H.domain) (hu : (u : K) ∈ fixed P) : H u ∈ fixed P := by
  obtain ⟨v, h1, h2⟩ := h u
  have : v = u := Subtype.ext (h1.trans hu)
  rw [this] at h2; exact h2.symm

/-- **The restriction** of `H` to the fixed vectors: domain `dom H ∩ fixed P`. -/
def part (H : K →ₗ.[ℂ] K) (P : K →L[ℂ] K) (h : Commutes H P) : fixed P →ₗ.[ℂ] fixed P where
  domain := H.domain.comap (fixed P).subtype
  toFun :=
    { toFun := fun u => ⟨H ⟨((u : fixed P) : K), u.2⟩, h.apply_fixed _ (u : fixed P).2⟩
      map_add' := fun a b => Subtype.ext (H.map_add ⟨_, a.2⟩ ⟨_, b.2⟩)
      map_smul' := fun c a => Subtype.ext (H.map_smul c ⟨_, a.2⟩) }

theorem part_apply {H : K →ₗ.[ℂ] K} {P : K →L[ℂ] K} (h : Commutes H P) (u : (part H P h).domain) : ((part H P h u : fixed P) : K) = H ⟨((u : fixed P) : K), u.2⟩ := rfl

variable [CompleteSpace K]

/-- **The restriction is self-adjoint.** -/
theorem part_selfAdjoint {H : K →ₗ.[ℂ] K} (hH : IsSelfAdjoint H) {P : K →L[ℂ] K} (hid : ∀ v, P (P v) = P v) (hsym : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) (h : Commutes H P) :
    haveI : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe
    IsSelfAdjoint (part H P h) := by
  have : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe
  have hd : Dense ((part H P h).domain : Set (fixed P)) := by
    intro y
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hH.dense_domain (y : K))
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => ⟨P (s n), hid _⟩, fun n => ?_, ?_⟩
    · obtain ⟨v, hv, -⟩ := h ⟨s n, hs n⟩
      change P (s n) ∈ H.domain
      rw [← hv]; exact v.2
    · rw [tendsto_subtype_rng]
      have := (P.continuous.tendsto (y : K)).comp hlim
      rwa [show P (y : K) = y from y.2] at this
  rw [isSelfAdjoint_def]
  refine le_antisymm ?_ (IsFormalAdjoint.le_adjoint hd fun u v => ?_)
  · refine ⟨fun y hy => ?_, fun {y y'} hyy => ?_⟩
    all_goals
      have weak : ∀ (y : (part H P h)†.domain) (u : H.domain), ⟪(((part H P h)† y : fixed P) : K), (u : K)⟫ = ⟪((y : fixed P) : K), H u⟫ := fun y u => by
        obtain ⟨v, h1, h2⟩ := h u
        have hv : (v : K) ∈ fixed P := by rw [h1]; exact hid _
        have h3 := adjoint_isFormalAdjoint hd y ⟨⟨(v : K), hv⟩, v.2⟩
        have h4 : ⟪(((part H P h)† y : fixed P) : K), (v : K)⟫ = ⟪((y : fixed P) : K), H v⟫ := h3
        rw [h1, h2, ← hsym, ← hsym] at h4
        rwa [show P (((part H P h)† y : fixed P) : K) = _ from ((part H P h)† y).2, show P ((y : fixed P) : K) = _ from (y : fixed P).2] at h4
    · obtain ⟨v, hv, -⟩ := mem_of_weak hH (weak ⟨y, hy⟩)
      change (y : K) ∈ H.domain
      rw [← hv]; exact v.2
    · obtain ⟨v, hv, hw⟩ := mem_of_weak hH (weak y)
      apply Subtype.ext
      rw [part_apply, ← hw]
      exact congrArg H (Subtype.ext (hv.trans (congrArg Subtype.val hyy)))
  · exact symm_of_selfAdjoint hH ⟨((u : fixed P) : K), u.2⟩ ⟨((v : fixed P) : K), v.2⟩

/-- `RegularOn`, copied word for word from the candidate's `InvariantSpectrum`. -/
def RegularOn (H : K →ₗ.[ℂ] K) (P : K → Prop) (E : ℝ) : Prop :=
  ∃ c > 0, (∀ u : H.domain, P u → c * ‖(u : K)‖ ≤ ‖H u - (E : ℂ) • (u : K)‖) ∧ ∀ y, P y → ∃ u : H.domain, P u ∧ H u - (E : ℂ) • (u : K) = y

omit [CompleteSpace K] in
/-- For real `E`, `RegularOn` says exactly that `E` is in the resolvent set of the restriction. -/
theorem regularOn_iff_resolvent {H : K →ₗ.[ℂ] K} {P : K →L[ℂ] K} (h : Commutes H P) (E : ℝ) : RegularOn H (fun v => P v = v) E ↔ InResolventSet (part H P h) E := by
  rw [inResolventSet_iff]
  constructor
  · rintro ⟨c, hc, hb, hs⟩
    refine ⟨c, hc, fun u => hb ⟨_, u.2⟩ (u : fixed P).2, fun y => ?_⟩
    obtain ⟨u, h1, h2⟩ := hs y y.2
    exact ⟨⟨⟨u, h1⟩, u.2⟩, Subtype.ext h2⟩
  · rintro ⟨c, hc, hb, hs⟩
    refine ⟨c, hc, fun u hu => hb ⟨⟨u, hu⟩, u.2⟩, fun y hy => ?_⟩
    obtain ⟨u, hu⟩ := hs ⟨y, hy⟩
    exact ⟨⟨_, u.2⟩, (u : fixed P).2, congrArg Subtype.val hu⟩

/-- **The link.** If `RegularOn` holds exactly for `E < 0`, the spectrum of the self-adjoint restriction, as a set of complex numbers, is `[0, ∞)`. -/
theorem spectrum_part {H : K →ₗ.[ℂ] K} (hH : IsSelfAdjoint H) {P : K →L[ℂ] K} (hid : ∀ v, P (P v) = P v) (hsym : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) (h : Commutes H P)
    (hM2 : ∀ E : ℝ, RegularOn H (fun v => P v = v) E ↔ E < 0) : spectrumSet (part H P h) = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  have : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe
  ext z
  change ¬ InResolventSet (part H P h) z ↔ _
  by_cases hz : z.im = 0
  · obtain ⟨E, rfl⟩ : ∃ E : ℝ, z = E := ⟨z.re, Complex.ext rfl (by simpa using hz)⟩
    rw [← regularOn_iff_resolvent h, hM2, not_lt]
    simp
  · exact ⟨fun h1 => absurd (nonreal (part_selfAdjoint hH hid hsym h) hz) h1, fun h1 => absurd h1.1 hz⟩

/-! ### An average on a larger space that preserves a closed subspace. This is the situation of the candidate. -/
section OnSubspace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {N : Submodule ℂ W}

/-- `FixedBy`, as in the candidate. -/
def FixedBy (A : W →L[ℂ] W) (v : N) : Prop := A (v : W) = v

/-- `A` on `N`. -/
def onSub (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) : N →L[ℂ] N := (A.comp N.subtypeL).codRestrict N hN

theorem onSub_coe (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) (v : N) : ((onSub A hN v : N) : W) = A (v : W) := rfl

theorem onSub_fixed (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) (v : N) : onSub A hN v = v ↔ FixedBy A v :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem onSub_idem (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) (hid : ∀ v, A (A v) = A v) (v : N) : onSub A hN (onSub A hN v) = onSub A hN v := Subtype.ext (hid _)

/-- Idempotent with residuals orthogonal to the fixed vectors: symmetric, so an orthogonal projection. -/
theorem onSub_symm (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) (hid : ∀ v, A (A v) = A v) (hres : ∀ v w, A w = w → ⟪v - A v, w⟫ = 0) (v w : N) : ⟪onSub A hN v, w⟫ = ⟪v, onSub A hN w⟫ := by
  change ⟪A (v : W), (w : W)⟫ = ⟪(v : W), A (w : W)⟫
  have h1 := hres (v : W) (A (w : W)) (hid _)
  have h2 := hres (w : W) (A (v : W)) (hid _)
  rw [inner_sub_left, sub_eq_zero] at h1
  rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at h2
  rw [h1, h2]

theorem onSub_commutes (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) {H : N →ₗ.[ℂ] N}
    (hc : ∀ u : H.domain, ∃ v : H.domain, (((v : N) : W), ((H v : N) : W)) = (A ((u : N) : W), A ((H u : N) : W))) : Commutes H (onSub A hN) := fun u => by
  obtain ⟨v, hv⟩ := hc u
  exact ⟨v, Subtype.ext (congrArg Prod.fst hv), Subtype.ext (congrArg Prod.snd hv)⟩

/-- Everything together. -/
theorem spectrum_onSub [CompleteSpace N] (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) {H : N →ₗ.[ℂ] N} (hH : IsSelfAdjoint H) (hid : ∀ v, A (A v) = A v) (hres : ∀ v w, A w = w → ⟪v - A v, w⟫ = 0)
    (hc : ∀ u : H.domain, ∃ v : H.domain, (((v : N) : W), ((H v : N) : W)) = (A ((u : N) : W), A ((H u : N) : W)))
    (hM2 : ∀ E : ℝ, RegularOn H (FixedBy A) E ↔ E < 0) : spectrumSet (part H (onSub A hN) (onSub_commutes A hN hc)) = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  refine spectrum_part hH (onSub_idem A hN hid) (onSub_symm A hN hid hres) _ fun E => ?_
  rw [← hM2 E, show (fun v : N => onSub A hN v = v) = FixedBy A from funext fun v => propext (onSub_fixed A hN v)]

theorem selfAdjoint_onSub [CompleteSpace N] (A : W →L[ℂ] W) (hN : ∀ v : N, A (v : W) ∈ N) {H : N →ₗ.[ℂ] N} (hH : IsSelfAdjoint H) (hid : ∀ v, A (A v) = A v) (hres : ∀ v w, A w = w → ⟪v - A v, w⟫ = 0)
    (hc : ∀ u : H.domain, ∃ v : H.domain, (((v : N) : W), ((H v : N) : W)) = (A ((u : N) : W), A ((H u : N) : W))) :
    haveI : CompleteSpace (fixed (onSub A hN)) := (fixed_closed (onSub A hN)).isComplete.completeSpace_coe
    IsSelfAdjoint (part H (onSub A hN) (onSub_commutes A hN hc)) :=
  part_selfAdjoint hH (onSub_idem A hN hid) (onSub_symm A hN hid hres) _
end OnSubspace

#print axioms inResolventSet_iff
#print axioms nonreal
#print axioms part_selfAdjoint
#print axioms regularOn_iff_resolvent
#print axioms spectrum_part
#print axioms spectrum_onSub
#print axioms selfAdjoint_onSub
end
end FCP.ReducedSpectrum
