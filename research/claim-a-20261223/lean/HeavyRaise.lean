import HeavySpace

/-! LOCAL CANDIDATE, not qualified. Raising `N`, abstractly: tool for showing that the heavy space is not zero.

`J` are rotation generators and `X_kb` commuting vector operators (coordinates). With `Z_c = X_oc + i X_ic` and `Y_c = X_ac + i X_bc`, the minor
`Z_c Y_d - Z_d Y_c` maps a highest-weight vector with `(J_ab + J_a'b') v = N v` to one with `N + 1`. Algebra only. -/
set_option autoImplicit false

namespace FCP.HeavyRaise
noncomputable section
open FCP.WeightRestriction
variable {ι κ V E : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `X_k` transforms as a vector. -/
def Vector (J : ι → ι → Module.End ℂ V) (X : ι → κ → Module.End ℂ V) : Prop :=
  ∀ i j k b v, J i j (X k b v) = X k b (J i j v) + ((if k = i then Complex.I • X j b v else 0) - (if k = j then Complex.I • X i b v else 0))

/-- The highest-weight equations with weights `w`, `N`. -/
def Eqs (J : ι → ι → Module.End ℂ V) (o i a b a' b' : ι) (w N : ℂ) (v : V) : Prop :=
  J o i v = w • v ∧ (∀ k, k ≠ o → k ≠ i → J o k v = (-Complex.I) • J i k v) ∧ J a b v + J a' b' v = N • v

/-- The minor. -/
def minor (X : ι → κ → Module.End ℂ V) (o i a b : ι) (c d : κ) (v : V) : V :=
  (X o c + Complex.I • X i c) ((X a d + Complex.I • X b d) v) - (X o d + Complex.I • X i d) ((X a c + Complex.I • X b c) v)

variable {J : ι → ι → Module.End ℂ V} {X : ι → κ → Module.End ℂ V}

/-- A commutator with two factors. -/
theorem two_step (T P S P' S' : Module.End ℂ V) (hP : ∀ v, T (P v) = P (T v) + P' v) (hS : ∀ v, T (S v) = S (T v) + S' v) (v : V) :
    T (P (S v)) = P (S (T v)) + (P' (S v) + P (S' v)) := by rw [hP, hS, map_add]; abel

theorem raise_minor (hX : Vector J X) (hc : ∀ k b l d v, X k b (X l d v) = X l d (X k b v)) {o i a b a' b' : ι} (hn : [o, i, a, b, a', b'].Nodup)
    (c d : κ) {w N : ℂ} {v : V} (hv : Eqs J o i a b a' b' w N v) : Eqs J o i a b a' b' (w + 1) (N + 1) (minor X o i a b c d v) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨oi, oa, ob, oa', ob'⟩, ⟨ia, ib, ia', ib'⟩, ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, a'b'⟩ := hn
  obtain ⟨h1, h2, h3⟩ := hv
  have ZZ : ∀ c d v, (X o c + Complex.I • X i c) ((X o d + Complex.I • X i d) v) = (X o d + Complex.I • X i d) ((X o c + Complex.I • X i c) v) := fun c d v => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    rw [hc o c o d, hc o c i d, hc i c o d, hc i c i d]; module
  -- `J_jk` with all indices different from those of `Z` or `Y`
  have far : ∀ {j k p q : ι}, p ≠ j → p ≠ k → q ≠ j → q ≠ k → ∀ c v, J j k ((X p c + Complex.I • X q c) v) =
      (X p c + Complex.I • X q c) (J j k v) + (0 : Module.End ℂ V) v := fun h1 h2 h3 h4 c v => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hX _ _ _ _ _, h1, h2, h3, h4, ite_false, sub_zero, add_zero, LinearMap.zero_apply]
  -- a plane acting on its own vector
  have own : ∀ {p q : ι}, p ≠ q → ∀ c v, J p q ((X p c + Complex.I • X q c) v) =
      (X p c + Complex.I • X q c) (J p q v) + (X p c + Complex.I • X q c) v := fun h1 c v => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hX _ _ _ _ _, h1, Ne.symm h1, ite_true, ite_false, smul_add, smul_sub, smul_zero, smul_smul,
      Complex.I_mul_I]
    module
  refine ⟨?_, fun k ko ki => ?_, ?_⟩
  · unfold minor
    rw [map_sub, two_step _ _ _ _ _ (own oi c) (far (Ne.symm oa) (Ne.symm ia) (Ne.symm ob) (Ne.symm ib) d),
      two_step _ _ _ _ _ (own oi d) (far (Ne.symm oa) (Ne.symm ia) (Ne.symm ob) (Ne.symm ib) c), h1]
    simp only [LinearMap.zero_apply, map_zero, add_zero, map_smul]
    module
  · -- `J_ok + i J_ik` kills `Z` and maps `Y` to a multiple of `Z`
    let T : Module.End ℂ V := J o k + Complex.I • J i k
    let r : ℂ := (if a = k then -Complex.I else 0) + (if b = k then 1 else 0)
    have hP : ∀ c v, T ((X o c + Complex.I • X i c) v) = (X o c + Complex.I • X i c) (T v) + (0 : Module.End ℂ V) v := fun c v => by
      simp only [T, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hX _ _ _ _ _, oi, Ne.symm oi, Ne.symm ko, Ne.symm ki, ite_true, ite_false, smul_add,
        smul_sub, smul_zero, smul_smul, Complex.I_mul_I, LinearMap.zero_apply]
      module
    have hS : ∀ c v, T ((X a c + Complex.I • X b c) v) = (X a c + Complex.I • X b c) (T v) + (r • (X o c + Complex.I • X i c)) v := fun c v => by
      simp only [T, r, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hX _ _ _ _ _, Ne.symm oa, Ne.symm ia, Ne.symm ob, Ne.symm ib, ite_false, smul_add,
        smul_smul, zero_sub, smul_neg]
      split_ifs with ha hb
      · exact absurd (ha.trans hb.symm) ab
      all_goals simp only [smul_smul, Complex.I_mul_I, smul_zero, neg_smul, one_smul, zero_smul, add_zero, zero_add, neg_zero, neg_neg, neg_mul]
      all_goals module
    have hT : T v = 0 := by
      change J o k v + Complex.I • J i k v = 0
      rw [h2 k ko ki, neg_smul, neg_add_cancel]
    have hD : T (minor X o i a b c d v) = 0 := by
      unfold minor
      rw [map_sub, two_step _ _ _ _ _ (hP c) (hS d), two_step _ _ _ _ _ (hP d) (hS c), hT]
      simp only [LinearMap.zero_apply, map_zero, zero_add, LinearMap.smul_apply r, map_smul]
      rw [ZZ c d, sub_self]
    have hD' : J o k (minor X o i a b c d v) + Complex.I • J i k (minor X o i a b c d v) = 0 := hD
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hD'
  · have e1 : J a b (minor X o i a b c d v) = minor X o i a b c d (J a b v) + minor X o i a b c d v := by
      unfold minor
      rw [map_sub, two_step _ _ _ _ _ (far oa ob ia ib c) (own ab d), two_step _ _ _ _ _ (far oa ob ia ib d) (own ab c)]
      simp only [LinearMap.zero_apply, zero_add]; abel
    have e2 : J a' b' (minor X o i a b c d v) = minor X o i a b c d (J a' b' v) := by
      unfold minor
      rw [map_sub, two_step _ _ _ _ _ (far oa' ob' ia' ib' c) (far aa' ab' ba' bb' d), two_step _ _ _ _ _ (far oa' ob' ia' ib' d) (far aa' ab' ba' bb' c)]
      simp only [LinearMap.zero_apply, map_zero, add_zero]
    have e3 : ∀ u u' : V, minor X o i a b c d u + minor X o i a b c d u' = minor X o i a b c d (u + u') := fun u u' => by
      unfold minor; simp only [map_add]; abel
    have e4 : minor X o i a b c d (N • v) = N • minor X o i a b c d v := by unfold minor; simp only [map_smul, smul_sub]
    rw [e1, e2, add_right_comm, e3, h3, e4]; module

/-- Coordinates keep us inside finite-dimensional stable spaces. -/
theorem enlarge [Finite ι] [Finite κ] (hX : Vector J X) {F : Submodule ℂ V} (hf : FiniteDimensional ℂ F) (hs : Stable J (fun _ => True) F) :
    ∃ F' : Submodule ℂ V, FiniteDimensional ℂ F' ∧ Stable J (fun _ => True) F' ∧ ∀ k b, ∀ v ∈ F, X k b v ∈ F' := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let F' : Submodule ℂ V := ⨆ p : ι × κ, F.map (X p.1 p.2)
  have hin : ∀ k b, ∀ v ∈ F, X k b v ∈ F' := fun k b v hv => Submodule.mem_iSup_of_mem (k, b) (Submodule.mem_map_of_mem hv)
  have hfm : ∀ p : ι × κ, FiniteDimensional ℂ (F.map (X p.1 p.2)) := fun p => Module.Finite.map _ _
  refine ⟨F', inferInstance, fun i j _ _ w hw => ?_, hin⟩
  refine Submodule.iSup_induction _ (motive := fun w => J i j w ∈ F') hw ?_ (by rw [map_zero]; exact F'.zero_mem) fun x y hx hy => by rw [map_add]; exact F'.add_mem hx hy
  rintro p _ ⟨v, hv, rfl⟩
  rw [hX]
  refine F'.add_mem (hin _ _ _ (hs i j trivial trivial v hv)) (F'.sub_mem ?_ ?_) <;> split_ifs
  exacts [F'.smul_mem _ (hin _ _ _ hv), F'.zero_mem, F'.smul_mem _ (hin _ _ _ hv), F'.zero_mem]

theorem enlarge_minor [Finite ι] [Finite κ] (hX : Vector J X) {F : Submodule ℂ V} (hf : FiniteDimensional ℂ F) (hs : Stable J (fun _ => True) F)
    (o i a b : ι) (c d : κ) {v : V} (hv : v ∈ F) : ∃ F' : Submodule ℂ V, FiniteDimensional ℂ F' ∧ Stable J (fun _ => True) F' ∧ minor X o i a b c d v ∈ F' := by
  obtain ⟨F₁, f1, s1, m1⟩ := enlarge hX hf hs
  obtain ⟨F₂, f2, s2, m2⟩ := enlarge hX f1 s1
  have z1 : ∀ p q c, (X p c + Complex.I • X q c) v ∈ F₁ := fun p q c => F₁.add_mem (m1 p c v hv) (F₁.smul_mem _ (m1 q c v hv))
  have z2 : ∀ p q c, ∀ u ∈ F₁, (X p c + Complex.I • X q c) u ∈ F₂ := fun p q c u hu => F₂.add_mem (m2 p c u hu) (F₂.smul_mem _ (m2 q c u hu))
  exact ⟨F₂, f2, s2, F₂.sub_mem (z2 _ _ _ _ (z1 _ _ _)) (z2 _ _ _ _ (z1 _ _ _))⟩

omit [DecidableEq ι] in
/-- **Cyclic spaces.** In the space generated by one vector `v` solving the equations, every nonzero stable subspace contains a nonzero solution. -/
theorem cyclic_meets (e : V →ₗ[ℂ] E) (he : Function.Injective e) (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g)))
    {o i a b a' b' : ι} {w N : ℂ} {v : V} (hv : Eqs J o i a b a' b' w N v) (hf : FiniteDimensional ℂ (generated J (fun _ => True) {v})) (U : Submodule ℂ V)
    (hU : U ≤ generated J (fun _ => True) {v}) (hUs : Stable J (fun _ => True) U) (h0 : U ≠ ⊥) : ∃ u ∈ U, u ≠ 0 ∧ Eqs J o i a b a' b' w N u := by
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU
  let P : Submodule ℂ E := U.map e
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  obtain ⟨u, hu, h1⟩ := (P.orthogonalProjectionOnto (e v)).2
  have hP : ∀ g ∈ U, inner ℂ (e u) (e g) = inner ℂ (e v) (e g) := fun g hg => by
    have h2 := (Submodule.mem_orthogonal' P _).mp (P.sub_starProjection_mem_orthogonal (e v)) _ (Submodule.mem_map_of_mem hg)
    have h3 : P.starProjection (e v) = e u := h1.symm
    rw [h3, inner_sub_left, sub_eq_zero] at h2
    exact h2.symm
  -- an equation with an adjoint passes from `v` to `u`
  have pass : ∀ A A' : Module.End ℂ V, (∀ f g, inner ℂ (e (A f)) (e g) = inner ℂ (e f) (e (A' g))) → (∀ g ∈ U, A g ∈ U) → (∀ g ∈ U, A' g ∈ U) → A v = 0 → A u = 0 :=
    fun A A' h2 h3 h4 h5 => he (by
      rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ), h2, hP _ (h4 _ (h3 u hu)), ← h2, h5, map_zero, inner_zero_left])
  have st : ∀ c d, ∀ g ∈ U, J c d g ∈ U := fun c d => hUs c d trivial trivial
  refine ⟨u, hu, fun h => h0 ?_, ?_, fun k h2 h3 => ?_, ?_⟩
  · -- `v` would be orthogonal to `U`, hence the whole space
    have hle : generated J (fun _ => True) {v} ≤ Pᗮ.comap e := generated_le (Set.singleton_subset_iff.mpr ((Submodule.mem_orthogonal' P _).mpr (by
      rintro _ ⟨g, hg, rfl⟩; rw [← hP g hg, h, map_zero, inner_zero_left]))) fun c d _ _ w hw => by
        rintro _ ⟨g, hg, rfl⟩
        rw [← hs]; exact hw _ ⟨_, st c d g hg, rfl⟩
    rw [Submodule.eq_bot_iff]
    exact fun g hg => he (by rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ)]; exact hle (hU hg) _ ⟨g, hg, rfl⟩)
  · refine sub_eq_zero.mp (pass (J o i - w • LinearMap.id) (J o i - (starRingEnd ℂ) w • LinearMap.id) (fun f g => ?_) (fun g hg => U.sub_mem (st _ _ g hg) (U.smul_mem _ hg))
      (fun g hg => U.sub_mem (st _ _ g hg) (U.smul_mem _ hg)) (sub_eq_zero.mpr hv.1))
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hs]
  · have h4 : J o k u + Complex.I • J i k u = 0 := pass (J o k + Complex.I • J i k) (J o k - Complex.I • J i k) (fun f g => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_add, map_smul, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, hs,
        Complex.conj_I]; ring) (fun g hg => U.add_mem (st _ _ g hg) (U.smul_mem _ (st _ _ g hg)))
      (fun g hg => U.sub_mem (st _ _ g hg) (U.smul_mem _ (st _ _ g hg))) (by
        change J o k v + Complex.I • J i k v = 0
        rw [hv.2.1 k h2 h3, neg_smul, neg_add_cancel])
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h4
  · refine sub_eq_zero.mp (pass (J a b + J a' b' - N • LinearMap.id) (J a b + J a' b' - (starRingEnd ℂ) N • LinearMap.id) (fun f g => ?_)
      (fun g hg => U.sub_mem (U.add_mem (st _ _ g hg) (st _ _ g hg)) (U.smul_mem _ hg))
      (fun g hg => U.sub_mem (U.add_mem (st _ _ g hg) (st _ _ g hg)) (U.smul_mem _ hg)) (sub_eq_zero.mpr hv.2.2))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_add, map_smul, inner_sub_left, inner_add_left, inner_sub_right,
      inner_add_right, inner_smul_left, inner_smul_right, hs]

#print axioms raise_minor
#print axioms enlarge_minor
#print axioms cyclic_meets
end
end FCP.HeavyRaise
