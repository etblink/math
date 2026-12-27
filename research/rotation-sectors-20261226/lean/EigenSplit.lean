import Reduction
import ReducedSpectrum

/-! LOCAL CANDIDATE, not qualified. Abstract part of target O1: a closed span of eigenvectors reduces a self-adjoint operator, and the spectrum of the restriction is the set of the eigenvalues, if finitely many lie below any bound. -/
set_option autoImplicit false

namespace FCP.EigenSplit
noncomputable section
open Filter Topology FCP.Reduction FCP.ReducedSpectrum
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : K →ₗ.[ℂ] K} {F : ℝ → Submodule ℂ K}

/-- `F l` consists of eigenvectors with eigenvalue `l`. -/
def Eigen (H : K →ₗ.[ℂ] K) (F : ℝ → Submodule ℂ K) : Prop := ∀ l, ∀ u ∈ F l, ∃ x : H.domain, (x : K) = u ∧ H x = (l : ℂ) • u

theorem solves (hF : Eigen H F) {s : ℂ} (hs : ∀ l, F l ≠ ⊥ → (l : ℂ) ≠ s) : Solves H (⨆ l, F l) s := solves_of_iSup fun l y hy => by
  by_cases h0 : F l = ⊥
  · rw [h0, Submodule.mem_bot] at hy
    exact ⟨0, Submodule.zero_mem _, by rw [hy, LinearPMap.map_zero]; simp⟩
  have hl : (l : ℂ) - s ≠ 0 := sub_ne_zero.mpr (hs l h0)
  obtain ⟨x, h1, h2⟩ := hF l y hy
  refine ⟨((l : ℂ) - s)⁻¹ • x, ?_, ?_⟩
  · change ((l : ℂ) - s)⁻¹ • (x : K) ∈ F l
    rw [h1]; exact Submodule.smul_mem _ _ hy
  · rw [LinearPMap.map_smul, h2]
    change ((l : ℂ) - s)⁻¹ • (l : ℂ) • y - s • ((l : ℂ) - s)⁻¹ • (x : K) = y
    rw [h1, smul_comm s, ← smul_sub, ← sub_smul, inv_smul_smul₀ hl]

theorem orthogonal (hs : ∀ x y : H.domain, inner ℂ (H x) (y : K) = inner ℂ (x : K) (H y)) (hF : Eigen H F) {l l' : ℝ} (h : l ≠ l') {u v : K} (hu : u ∈ F l) (hv : v ∈ F l') : inner ℂ u v = 0 := by
  obtain ⟨x, h1, h2⟩ := hF l u hu
  obtain ⟨y, h3, h4⟩ := hF l' v hv
  have h5 := hs x y
  rw [h1, h2, h3, h4, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h5
  have h6 : ((l : ℂ) - l') * inner ℂ u v = 0 := by rw [sub_mul, sub_eq_zero]; exact h5
  exact (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))

/-- Distance of a real number from the eigenvalues. -/
theorem gap (hd : ∀ L : ℝ, {l | l ≤ L ∧ F l ≠ ⊥}.Finite) {e : ℝ} (he : F e = ⊥) : ∃ d > 0, ∀ l, F l ≠ ⊥ → d ≤ |l - e| := by
  have h4 : {l : ℝ | l ≤ e + 1 ∧ F l ≠ ⊥}ᶜ ∈ 𝓝 e := (hd _).isClosed.isOpen_compl.mem_nhds fun h => h.2 he
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h4
  refine ⟨min r 1, lt_min hr one_pos, fun l hl => ?_⟩
  by_contra h5
  rw [not_le, lt_min_iff] at h5
  refine hb (show l ∈ Metric.ball e r by rw [Metric.mem_ball, Real.dist_eq]; exact h5.1) ⟨?_, hl⟩
  linarith [(abs_lt.mp h5.2).2]

theorem finite_bound (hs : ∀ x y : H.domain, inner ℂ (H x) (y : K) = inner ℂ (x : K) (H y)) (hF : Eigen H F) {e d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ l, F l ≠ ⊥ → d ≤ |l - e|) (u : H.domain) (hu : (u : K) ∈ ⨆ l, F l) :
    d * ‖(u : K)‖ ≤ ‖H u - (e : ℂ) • (u : K)‖ := by
  classical
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp F (u : K)).mp hu
  choose x h1 h2 using fun l => hF l (f l) (hf l)
  have e1 : u = ∑ l ∈ f.support, x l := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl fun l _ => h1 l]; exact hsum.symm)
  have e2 : H u - (e : ℂ) • (u : K) = ∑ l ∈ f.support, ((l - e : ℝ) : ℂ) • f l := by
    have h3 : H u = ∑ l ∈ f.support, H (x l) := by rw [e1]; exact map_sum H.toFun x f.support
    rw [h3, ← hsum, Finsupp.sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [h2]; push_cast; rw [sub_smul]
  have py : ∀ g : ℝ → K, (∀ l, g l ∈ F l) → ‖∑ l ∈ f.support, g l‖ ^ 2 = ∑ l ∈ f.support, ‖g l‖ ^ 2 := fun g hg => by
    have h3 : (inner ℂ (∑ l ∈ f.support, g l) (∑ l ∈ f.support, g l) : ℂ) = ((∑ l ∈ f.support, ‖g l‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [inner_sum, Finset.sum_eq_single l (fun l' _ h => orthogonal hs hF (Ne.symm h) (hg l) (hg l')) fun h => absurd hl h, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [inner_self_eq_norm_sq_to_K] at h3
    exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h3)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [e2, py _ fun l => Submodule.smul_mem _ _ (hf l), mul_pow, ← hsum, Finsupp.sum, py _ hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases h0 : f l = 0
  · rw [h0]; simp
  have h5 := hd l fun h => h0 (by have := hf l; rwa [h, Submodule.mem_bot] at this)
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 h5 2) (sq_nonneg _)

variable [CompleteSpace K]

/-- The closed span. -/
def Sp (F : ℝ → Submodule ℂ K) : Submodule ℂ K := (⨆ l, F l).topologicalClosure
omit [CompleteSpace K] in
theorem Sp_closed (F : ℝ → Submodule ℂ K) : IsClosed (Sp F : Set K) := Submodule.isClosed_topologicalClosure _
instance (F : ℝ → Submodule ℂ K) : CompleteSpace (Sp F) := (Sp_closed F).completeSpace_coe

/-- The orthogonal projection onto it. -/
def pr (F : ℝ → Submodule ℂ K) : K →L[ℂ] K := (Sp F).starProjection
theorem pr_iff (v : K) : pr F v = v ↔ v ∈ Sp F := Submodule.starProjection_eq_self_iff
theorem pr_idem (v : K) : pr F (pr F v) = pr F v := (pr_iff _).mpr (Submodule.starProjection_apply_mem _ _)
theorem pr_symm (v w : K) : inner ℂ (pr F v) w = inner ℂ v (pr F w) := (Sp F).inner_starProjection_left_eq_right v w

variable (hH : IsSelfAdjoint H) (hF : Eigen H F)
include hH hF

theorem part_of (u : H.domain) : ∃ u' : H.domain, (u' : K) = pr F u ∧ H u' = pr F (H u) ∧
    ∃ w : ℕ → H.domain, (∀ n, (w n : K) ∈ ⨆ l, F l) ∧ Tendsto (fun n => (w n : K)) atTop (𝓝 (u' : K)) ∧ Tendsto (fun n => H (w n)) atTop (𝓝 (H u')) := by
  have hn : ∀ s : ℂ, s.im ≠ 0 → Solves H (⨆ l, F l) s := fun s hs => solves hF fun l _ h => hs (by rw [← h, Complex.ofReal_im])
  obtain ⟨u', h1, h2, h3, h4, h5⟩ := reduce hH.isClosed (symm_of_selfAdjoint hH) (hn _ (by simp)) (hn _ (by simp)) u
  have key : ∀ x y : K, y ∈ Sp F → x - y ∈ (⨆ l, F l)ᗮ → y = pr F x := fun x y hy hxy =>
    (Submodule.eq_starProjection_of_mem_orthogonal hy (by unfold Sp; rwa [Submodule.orthogonal_closure])).symm
  exact ⟨u', key _ _ h1 h2, key _ _ h3 h4, h5⟩

/-- **The closed span of the eigenvectors reduces `H`.** -/
theorem commutes : Commutes H (pr F) := fun u => let ⟨u', h1, h2, _⟩ := part_of hH hF u; ⟨u', h1, h2⟩

theorem bound {e d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ l, F l ≠ ⊥ → d ≤ |l - e|) (u : H.domain) (hu : pr F u = u) : d * ‖(u : K)‖ ≤ ‖H u - (e : ℂ) • (u : K)‖ := by
  obtain ⟨u', h1, -, w, h5, h6, h7⟩ := part_of hH hF u
  have h8 : u' = u := Subtype.ext (h1.trans hu)
  rw [h8] at h6 h7
  exact le_of_tendsto_of_tendsto' (h6.norm.const_mul d) (h7.sub (h6.const_smul (e : ℂ))).norm fun n => finite_bound (symm_of_selfAdjoint hH) hF hd0 hd (w n) (h5 n)

/-- Away from the eigenvalues the restriction has a bounded inverse, and only there. -/
theorem regular_iff (hd : ∀ L : ℝ, {l | l ≤ L ∧ F l ≠ ⊥}.Finite) (e : ℝ) : RegularOn H (fun v => pr F v = v) e ↔ F e = ⊥ := by
  constructor
  · rintro ⟨c, hc, h1, -⟩
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨x, h2, h3⟩ := hF e u hu
    have h4 := h1 x (by rw [h2]; exact (pr_iff u).mpr (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem e hu)))
    rw [h3, h2, sub_self, norm_zero] at h4
    exact norm_eq_zero.mp (le_antisymm (by by_contra h; push Not at h; nlinarith) (norm_nonneg _))
  · intro he
    obtain ⟨d, hd0, hd1⟩ := gap hd he
    refine ⟨d, hd0, bound hH hF hd0.le hd1, fun y hy => ?_⟩
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (show y ∈ closure ((⨆ l, F l : Submodule ℂ K) : Set K) from (pr_iff y).mp hy)
    choose u hu huy using fun n => solves hF (s := (e : ℂ)) (fun l hl h => hl (by rw [Complex.ofReal_injective h]; exact he)) (s n) (hs n)
    have hc : CauchySeq fun n => (u n : K) := by
      have h1 := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h1 (d * ε) (mul_pos hd0 hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h2 := hN m hm n hn
      have h3 := finite_bound (symm_of_selfAdjoint hH) hF hd0.le hd1 (u m - u n) (Submodule.sub_mem _ (hu m) (hu n))
      have h4 : H (u m - u n) - (e : ℂ) • ((u m - u n : H.domain) : K) = s m - s n := by
        rw [← huy m, ← huy n, LinearPMap.map_sub]; push_cast; module
      rw [h4] at h3
      rw [dist_eq_norm] at h2 ⊢
      exact lt_of_mul_lt_mul_left (h3.trans_lt h2) hd0.le
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    have hAu : Tendsto (fun n => H (u n)) atTop (𝓝 (y + (e : ℂ) • x)) := (hlim.add (hx.const_smul (e : ℂ))).congr fun n => by rw [← huy n, sub_add_cancel]
    have hg : ((x, y + (e : ℂ) • x) : K × K) ∈ H.graph := hH.isClosed.mem_of_tendsto (hx.prodMk_nhds hAu) (Eventually.of_forall fun n => H.mem_graph (u n))
    obtain ⟨v, hv, hAv⟩ := (LinearPMap.mem_graph_iff H).mp hg
    refine ⟨v, (pr_iff _).mpr ?_, by rw [hAv, hv]; exact add_sub_cancel_right _ _⟩
    rw [hv]; exact mem_closure_of_tendsto hx (Eventually.of_forall hu)

/-- **The spectrum of the restriction is the set of eigenvalues.** -/
theorem spectrum_eq (hd : ∀ L : ℝ, {l | l ≤ L ∧ F l ≠ ⊥}.Finite) : spectrumSet (part H (pr F) (commutes hH hF)) = {z : ℂ | ∃ l : ℝ, z = l ∧ F l ≠ ⊥} := by
  have : CompleteSpace (fixed (pr F)) := (fixed_closed _).isComplete.completeSpace_coe
  ext z
  change ¬ InResolventSet _ z ↔ _
  by_cases hz : z.im = 0
  · obtain ⟨E, rfl⟩ : ∃ E : ℝ, z = E := ⟨z.re, Complex.ext rfl (by simpa using hz)⟩
    rw [← regularOn_iff_resolvent, regular_iff hH hF hd]
    exact ⟨fun h => ⟨E, rfl, h⟩, fun ⟨l, h1, h2⟩ => by rwa [Complex.ofReal_injective h1]⟩
  · refine ⟨fun h1 => absurd (nonreal (part_selfAdjoint hH pr_idem pr_symm _) hz) h1, fun ⟨l, h1, _⟩ => absurd (by rw [h1, Complex.ofReal_im]) hz⟩

#print axioms commutes
#print axioms regular_iff
#print axioms spectrum_eq
end
end FCP.EigenSplit
