import OddSpace

/-! LOCAL CANDIDATE, not qualified. Witness for `OddSpace.odd`, first part: algebra.

A family `v_k` that rotates like the coordinates `x_k` gives a highest-weight vector `v_8 + i v_7` of type `(1,0,0,0)`, and the finite-dimensional stable space it generates meets the equations. -/
set_option autoImplicit false

namespace FCP.VectorFamily
noncomputable section
open FCP.WeightRestriction FCP.HeavySplit FCP.OddSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {J : Fin 9 → Fin 9 → Module.End ℂ V} {v : Fin 9 → V}

/-- `v` rotates like the coordinates. -/
def IsVec (J : Fin 9 → Fin 9 → Module.End ℂ V) (v : Fin 9 → V) : Prop :=
  ∀ i j k, J i j (v k) = (if k = i then Complex.I • v j else 0) - if k = j then Complex.I • v i else 0

theorem diag (hJ : Rotations J) (j : Fin 9) : J j j = 0 := by
  have h1 := hJ.anti j j
  have h2 : (2 : ℂ) • J j j = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The planes through one axis suffice. -/
theorem isVec_of_planes (hJ : Rotations J) (p : Fin 9) (h : ∀ i, i ≠ p → ∀ k, J i p (v k) = (if k = i then Complex.I • v p else 0) - if k = p then Complex.I • v i else 0) : IsVec J v := by
  have h' : ∀ i k, J i p (v k) = (if k = i then Complex.I • v p else 0) - if k = p then Complex.I • v i else 0 := fun i k => by
    by_cases hi : i = p
    · rw [hi, diag hJ, LinearMap.zero_apply, sub_self]
    · exact h i hi k
  intro i j k
  by_cases hij : i = j
  · rw [hij, diag hJ, LinearMap.zero_apply, sub_self]
  by_cases hj : j = p
  · rw [hj]; exact h' i k
  by_cases hi : i = p
  · rw [hi, hJ.anti j p, LinearMap.neg_apply, h', neg_sub]
  have hc := congrArg (fun T : Module.End ℂ V => T (v k)) (hJ.comm i p j p)
  simp only [ite_eq_right (Ne.symm hj), ite_eq_right hij, ite_eq_right hi, ite_true, zero_sub, sub_zero, add_zero] at hc
  have hc2 : J i p (J j p (v k)) - J j p (J i p (v k)) = (-Complex.I) • -(J i j (v k)) := hc
  have e : J i j (v k) = (-Complex.I) • (J i p (J j p (v k)) - J j p (J i p (v k))) := by
    rw [hc2, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  rw [e, h' j k, h' i k]
  have a1 : ∀ i j : Fin 9, i ≠ p → j ≠ p → i ≠ j → J i p (v j) = 0 := fun i j a b c => by rw [h', ite_eq_right (Ne.symm c), ite_eq_right b, sub_zero]
  have a2 : ∀ i : Fin 9, i ≠ p → J i p (v p) = -(Complex.I • v i) := fun i a => by rw [h', ite_eq_right (Ne.symm a), ite_eq_left rfl, zero_sub]
  have s : ∀ w : V, (-Complex.I) • (Complex.I • Complex.I • w) = Complex.I • w := fun w => by rw [smul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  by_cases k1 : k = i
  · subst k1
    have b1 : (if k = j then Complex.I • v p else 0) - (if k = p then Complex.I • v j else 0) = 0 := by rw [ite_eq_right hij, ite_eq_right hi, sub_zero]
    have b2 : (if k = k then Complex.I • v p else 0) - (if k = p then Complex.I • v k else 0) = Complex.I • v p := by rw [ite_eq_left rfl, ite_eq_right hi, sub_zero]
    rw [b1, b2, map_zero, map_smul, a2 j hj, zero_sub]
    simp only [smul_neg, neg_neg, s, ite_true, ite_eq_right hij, sub_zero]
  by_cases k2 : k = j
  · subst k2
    have b1 : (if k = k then Complex.I • v p else 0) - (if k = p then Complex.I • v k else 0) = Complex.I • v p := by rw [ite_eq_left rfl, ite_eq_right hj, sub_zero]
    have b2 : (if k = i then Complex.I • v p else 0) - (if k = p then Complex.I • v i else 0) = 0 := by rw [ite_eq_right k1, ite_eq_right hj, sub_zero]
    rw [b1, b2, map_zero, map_smul, a2 i hi, sub_zero, smul_neg, smul_neg, s, ite_eq_right k1, ite_eq_left rfl, zero_sub]
  by_cases k3 : k = p
  · subst k3
    have b : ∀ j, k ≠ j → (if k = j then Complex.I • v k else 0) - (if k = k then Complex.I • v j else 0) = -(Complex.I • v j) := fun j hj => by rw [ite_eq_right hj, ite_eq_left rfl, zero_sub]
    rw [b j k2, b i k1, map_neg, map_neg, map_smul, map_smul, a1 i j hi hj hij, a1 j i hj hi (Ne.symm hij), ite_eq_right k1, ite_eq_right k2]
    simp
  · simp only [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, sub_zero, map_zero, smul_zero]

/-- The highest-weight vector. -/
def top (v : Fin 9 → V) : V := v 8 + Complex.I • v 7

theorem top_hw (h : IsVec J v) : OddHW J (top v) := by
  have hI : ∀ w : V, Complex.I • Complex.I • w = -w := fun w => by rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  refine ⟨1, odd_one, ?_, fun k k8 k7 => ?_, fun i j i8 i7 j8 j7 => ?_⟩
  · unfold top
    rw [map_add, map_smul, h, h, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, sub_zero, zero_sub, smul_neg, hI, neg_neg, Int.cast_one, one_smul, add_comm]
  · have b1 : J 8 k (v 8) = Complex.I • v k := by rw [h, ite_eq_left rfl, ite_eq_right (Ne.symm k8), sub_zero]
    have b2 : J 8 k (v 7) = 0 := by rw [h, ite_eq_right (by decide), ite_eq_right (Ne.symm k7), sub_zero]
    have b3 : J 7 k (v 8) = 0 := by rw [h, ite_eq_right (by decide), ite_eq_right (Ne.symm k8), sub_zero]
    have b4 : J 7 k (v 7) = Complex.I • v k := by rw [h, ite_eq_left rfl, ite_eq_right (Ne.symm k7), sub_zero]
    unfold top
    rw [map_add, map_smul, map_add, map_smul, b1, b2, b3, b4, hI, smul_zero, add_zero, zero_add, smul_neg, neg_smul, neg_neg]
  · unfold top
    rw [map_add, map_smul, h, h, ite_eq_right (Ne.symm i8), ite_eq_right (Ne.symm j8), ite_eq_right (Ne.symm i7), ite_eq_right (Ne.symm j7), sub_self, smul_zero, add_zero]

theorem span_stable (h : IsVec J v) : Stable J (fun _ => True) (Submodule.span ℂ (Set.range v)) := fun i j _ _ w hw => by
  have hs : ∀ k, v k ∈ Submodule.span ℂ (Set.range v) := fun k => Submodule.subset_span ⟨k, rfl⟩
  refine Submodule.span_induction (p := fun w _ => J i j w ∈ Submodule.span ℂ (Set.range v)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, rfl⟩
    rw [h]
    refine Submodule.sub_mem _ ?_ ?_ <;> split_ifs
    exacts [Submodule.smul_mem _ _ (hs j), Submodule.zero_mem _, Submodule.smul_mem _ _ (hs i), Submodule.zero_mem _]
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem top_mem : top v ∈ Submodule.span ℂ (Set.range v) := Submodule.add_mem _ (Submodule.subset_span ⟨8, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨7, rfl⟩))

/-- **The space generated by one vector satisfying the equations meets them.** -/
theorem generated_meets {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : V →ₗ[ℂ] E} (he : Function.Injective e) (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g)))
    {w : V} (hw : OddHW J w) (hf : FiniteDimensional ℂ (generated J (fun _ => True) {w})) : Meets J (equations J) (generated J (fun _ => True) {w}) := fun U hU hUs h0 => by
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU
  obtain ⟨T, h1, h2, h3⟩ := exists_projection he hs U hUs
  obtain ⟨k, hk⟩ := (equations_iff J w).mpr hw
  refine ⟨T w, h1 w, fun hz => h0 ?_, k, fun A hA => ?_⟩
  · have hle : generated J (fun _ => True) {w} ≤ LinearMap.ker T := generated_le (Set.singleton_subset_iff.mpr hz) fun a b _ _ f hf => by
      change T (J a b f) = 0
      rw [h3, show T f = 0 from hf, map_zero]
    rw [Submodule.eq_bot_iff]
    intro g hg
    have h4 := h2 g hg g
    rw [show T g = 0 from hle (hU hg), map_zero, inner_zero_right] at h4
    exact he (by rw [inner_self_eq_zero.mp h4, map_zero])
  · rw [← equations_comm J T h3 k A hA, hk A hA, map_zero]

theorem top_space {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : V →ₗ[ℂ] E} (he : Function.Injective e) (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g)))
    (h : IsVec J v) : ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ Stable J (fun _ => True) W ∧ Meets J (equations J) W ∧ top v ∈ W := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hg : FiniteDimensional ℂ (generated J (fun _ => True) {top v}) := Submodule.finiteDimensional_of_le (generated_le (Set.singleton_subset_iff.mpr top_mem) (span_stable h))
  exact ⟨_, hg, generated_stable _ _ _, generated_meets he hs (top_hw h) hg, mem_generated _ _ _ rfl⟩

#print axioms isVec_of_planes
#print axioms top_space
end
end FCP.VectorFamily
