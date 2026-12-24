import MixedTypes

/-! LOCAL CANDIDATE, not qualified. The space of heavy core functions, and the CLA2 bounds on it.

`heavy` is the set of core functions lying in some good space (`Good`: finite dimensional, rotation stable, every nonzero stable subspace has a
highest-weight vector with `N ≥ 3`, `N` not fixed). It is a linear subspace, stable under rotations. With constants independent of the axes:
`c ∫ |x| |f|² ≤ q(f) + C ∫ |f|²`, compactness at bounded energy, and `ε ∫ |f|² ≤ q(f)`. Nothing about types with `λ₂ + λ₃ ≤ 2`; not a gap of the Hamiltonian. -/
set_option autoImplicit false

namespace FCP.HeavySpace
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.ValleyForm FCP.ValleyBound FCP.CellBound FCP.ClassBound FCP.AngularCutoff FCP.FrozenForm FCP.TypeStates FCP.LowEnergy

-- The original paired algebra data.
local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

attribute [local irreducible] FCP.CoreRotation.rotation

/-- `v` is a highest-weight vector in the sense used here, with `(J_ab + J_a'b') v = N v` and `N ≥ 3`. -/
def HW (o i a b a' b' : Fin 9) (v : SmoothCore 2) : Prop := ∃ (w : ℂ) (N : ℝ), 3 ≤ N ∧ rot M o i v = w • v ∧
  (∀ k, k ≠ o → k ≠ i → rot M o k v = (-Complex.I) • rot M i k v) ∧ rot M a b v + rot M a' b' v = (N : ℂ) • v

def Good (o i a b a' b' : Fin 9) (W : Submodule ℂ (SmoothCore 2)) : Prop :=
  FiniteDimensional ℂ W ∧ Stable (rot M) (fun _ => True) W ∧
    ∀ U ≤ W, Stable (rot M) (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ HW o i a b a' b' v

section Linear
variable {o i a b a' b' : Fin 9}

/-- The equations of a highest-weight vector. -/
def equations (o i a b a' b' : Fin 9) (k : ℂ × {N : ℝ // 3 ≤ N}) : Submodule ℂ (Module.End ℂ (SmoothCore 2)) :=
  Submodule.span ℂ ({rot M o i - k.1 • 1} ∪ {A | ∃ l, l ≠ o ∧ l ≠ i ∧ A = rot M o l + Complex.I • rot M i l} ∪
    {rot M a b + rot M a' b' - ((k.2 : ℝ) : ℂ) • 1})

theorem equations_iff (v : SmoothCore 2) : (∃ k, ∀ A ∈ equations o i a b a' b' k, A v = 0) ↔ HW o i a b a' b' v := by
  constructor
  · rintro ⟨⟨w, N, hN⟩, h⟩
    refine ⟨w, N, hN, ?_, fun l h1 h2 => ?_, ?_⟩
    · exact sub_eq_zero.mp (h _ (Submodule.subset_span (Or.inl (Or.inl rfl))))
    · have h3 : rot M o l v + Complex.I • rot M i l v = 0 := h _ (Submodule.subset_span (Or.inl (Or.inr ⟨l, h1, h2, rfl⟩)))
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h3
    · exact sub_eq_zero.mp (h _ (Submodule.subset_span (Or.inr rfl)))
  · rintro ⟨w, N, hN, h1, h2, h3⟩
    refine ⟨⟨w, N, hN⟩, fun A hA => ?_⟩
    refine Submodule.span_induction (p := fun A _ => A v = 0) ?_ rfl ?_ ?_ hA
    · rintro A ((rfl | ⟨l, h4, h5, rfl⟩) | rfl)
      · exact sub_eq_zero.mpr h1
      · change rot M o l v + Complex.I • rot M i l v = 0
        rw [h2 l h4 h5, neg_smul, neg_add_cancel]
      · exact sub_eq_zero.mpr h3
    · intro A B _ _ hA hB; rw [LinearMap.add_apply, hA, hB, add_zero]
    · intro r A _ hA; rw [LinearMap.smul_apply, hA, smul_zero]

theorem equations_stable (S : Submodule ℂ (SmoothCore 2)) (hS : Stable (rot M) (fun _ => True) S) (k : ℂ × {N : ℝ // 3 ≤ N}) :
    ∀ A ∈ equations o i a b a' b' k, ∀ v ∈ S, A v ∈ S := fun A hA v hv => by
  have st : ∀ c d, rot M c d v ∈ S := fun c d => hS c d trivial trivial v hv
  refine Submodule.span_induction (p := fun A _ => A v ∈ S) ?_ S.zero_mem ?_ ?_ hA
  · rintro A ((rfl | ⟨l, h4, h5, rfl⟩) | rfl)
    · exact S.sub_mem (st _ _) (S.smul_mem _ hv)
    · exact S.add_mem (st _ _) (S.smul_mem _ (st _ _))
    · exact S.sub_mem (S.add_mem (st _ _) (st _ _)) (S.smul_mem _ hv)
  · intro A B _ _ hA hB; exact S.add_mem hA hB
  · intro r A _ hA; exact S.smul_mem r hA

theorem good_sup {W₁ W₂ : Submodule ℂ (SmoothCore 2)} (h1 : Good o i a b a' b' W₁) (h2 : Good o i a b a' b' W₂) : Good o i a b a' b' (W₁ ⊔ W₂) := by
  obtain ⟨f1, s1, m1⟩ := h1
  obtain ⟨f2, s2, m2⟩ := h2
  refine ⟨inferInstance, fun c d _ _ w hw => ?_, fun U hU hs h0 => ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]; exact Submodule.add_mem_sup (s1 c d trivial trivial x hx) (s2 c d trivial trivial y hy)
  · obtain ⟨v, hv, hv0, h⟩ := FCP.MixedTypes.meets_sup coreToL2 coreToL2_injective rot_symmetric s1 s2 (equations o i a b a' b')
      (fun S hS k => equations_stable S hS k)
      (fun U hU hs h0 => by obtain ⟨v, hv, hv0, h⟩ := m1 U hU hs h0; exact ⟨v, hv, hv0, (equations_iff v).mpr h⟩)
      (fun U hU hs h0 => by obtain ⟨v, hv, hv0, h⟩ := m2 U hU hs h0; exact ⟨v, hv, hv0, (equations_iff v).mpr h⟩) U hU hs h0
    exact ⟨v, hv, hv0, (equations_iff v).mp h⟩

/-- **The space of heavy core functions.** -/
def heavy (o i a b a' b' : Fin 9) : Submodule ℂ (SmoothCore 2) where
  carrier := {f | ∃ W, Good o i a b a' b' W ∧ f ∈ W}
  zero_mem' := ⟨⊥, ⟨inferInstance, fun c d _ _ w hw => by rw [(Submodule.mem_bot ℂ).mp hw, map_zero]; exact Submodule.zero_mem _,
    fun U hU _ h0 => absurd (le_bot_iff.mp hU) h0⟩, Submodule.zero_mem _⟩
  add_mem' := fun ⟨W₁, h1, hf⟩ ⟨W₂, h2, hg⟩ => ⟨W₁ ⊔ W₂, good_sup h1 h2, Submodule.add_mem_sup hf hg⟩
  smul_mem' := fun r _ ⟨W, h, hf⟩ => ⟨W, h, W.smul_mem r hf⟩

theorem heavy_stable : Stable (rot M) (fun _ => True) (heavy o i a b a' b') := fun c d _ _ _ ⟨W, h, hf⟩ => ⟨W, h, h.2.1 c d trivial trivial _ hf⟩
end Linear

section Hamiltonian
open FCP.MixedTypes

/-- **`H = (1/16) Σ_α Q_α²` on the full core:** symmetric, with the charge form, and commuting with rotations. -/
theorem exists_hamiltonian (D : AlgebraData 2) : ∃ H : Module.End ℂ (SmoothCore 2), (∀ f, H f = (1 / 16 : ℂ) • ∑ α : SpinIndex, D.charge α (D.charge α f)) ∧
    (∀ f g, inner ℂ (coreToL2 (H f)) (coreToL2 g) = inner ℂ (coreToL2 f) (coreToL2 (H g))) ∧
    (∀ f, (inner ℂ (coreToL2 (H f)) (coreToL2 f)).re = D.coreForm f) ∧ ∀ c d f, H (rot D c d f) = rot D c d (H f) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : SpinIndex → Module.End ℂ (SmoothCore 2), ∀ α f, D.charge α f = Q α f := ⟨fun α => D.charge α, fun _ _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 9 → Fin 9 → Module.End ℂ (SmoothCore 2), ∀ c d, rot D c d = R c d := ⟨_, fun _ _ => rfl⟩
  have hs : ∀ α f g, inner ℂ (coreToL2 (Q α f)) (coreToL2 g) = inner ℂ (coreToL2 f) (coreToL2 (Q α g)) := fun α f g => by
    rw [← hQ, ← hQ]; exact D.charge_symmetric α f g
  have hc : ∀ c d, c ≠ d → ∀ α f, R c d (Q α f) = Q α (R c d f) + FCP.RotationAlgebra.spinorCombination (D.gamma c * D.gamma d) (fun β => Q β f) α :=
    fun c d hcd => by
      have h := FCP.CoreRotation.rotation_charge_commutator D hcd
      have e : ∀ g, FCP.CoreRotation.rotation D c d g = R c d g := fun g => by rw [← hR, rot_eq _ hcd]
      simp only [e, hQ] at h
      exact h
  have hz : ∀ c, R c c = 0 := fun c => by
    have h1 := (FCP.FrameField.rot_rotations D).anti c c
    rw [hR] at h1
    have h2 : (2 : ℂ) • R c c = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨square Q, fun f => ?_, square_symmetric coreToL2 Q hs, fun f => ?_, fun c d f => ?_⟩
  · rw [square_apply]; simp only [hQ]
  · rw [square_form coreToL2 Q hs]; unfold coreForm; simp only [hQ]
  · rw [hR]
    by_cases hcd : c = d
    · rw [← hcd, hz, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · exact square_comm_spinor Q (R c d) (D.gamma c * D.gamma d) (FCP.CoreEstimate.gamma_antisymm D hcd) (hc c d hcd) f
end Hamiltonian

section Weight

/-- `⟨x⟩ = √(1 + |x|²)`. -/
def bracket (x : Boson 2) : ℝ := √(1 + ‖x‖ ^ 2)

theorem bracket_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bracket :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

theorem bracket_angular : Angular bracket := by
  have e : bracket = fun x => (fun G : ColorIndex 2 → ColorIndex 2 → ℝ => √(1 + ∑ b : Fin 3, G b b)) (gram x) := funext fun x => by
    simp only [FCP.ColourPartition.trace_gram]; rfl
  rw [e]
  refine angular_gram (N := 2) (φ := fun G => √(1 + ∑ b : Fin 3, G b b)) fun x => ?_
  have h1 : DifferentiableAt ℝ (fun G : ColorIndex 2 → ColorIndex 2 → ℝ => 1 + ∑ b : Fin 3, G b b) (gram x) :=
    (DifferentiableAt.fun_sum fun b _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ColorIndex 2 => ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ColorIndex 2 => ColorIndex 2 → ℝ) b)).differentiableAt).const_add _
  exact h1.sqrt (by rw [FCP.ColourPartition.trace_gram]; positivity)

theorem bracket_ge (x : Boson 2) : ‖x‖ ≤ bracket x := Real.le_sqrt_of_sq_le (by linarith)
theorem bracket_le (x : Boson 2) : bracket x ≤ 1 + ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg x]

theorem bracket_inner (f : SmoothCore 2) : (inner ℂ (coreToL2 (realCutoff bracket bracket_smooth f)) (coreToL2 f)).re = ∫ x, bracket x * ‖f x‖ ^ 2 := by
  rw [coreToL2_inner]
  have h : ∀ x, inner ℂ (realCutoff bracket bracket_smooth f x) (f x) = ((bracket x * ‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    change inner ℂ ((bracket x : ℂ) • f x) (f x) = _
    rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow]; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall h)]
  exact (congrArg Complex.re integral_complex_ofReal).trans (Complex.ofReal_re _)

/-- Multiplication by `⟨x⟩`: symmetric and commuting with rotations. -/
theorem exists_weight (D : AlgebraData 2) : ∃ Y : Module.End ℂ (SmoothCore 2),
    (∀ f g, inner ℂ (coreToL2 (Y f)) (coreToL2 g) = inner ℂ (coreToL2 f) (coreToL2 (Y g))) ∧
    (∀ f, (inner ℂ (coreToL2 (Y f)) (coreToL2 f)).re = ∫ x, bracket x * ‖f x‖ ^ 2) ∧ ∀ c d f, Y (rot D c d f) = rot D c d (Y f) := by
  have h1 := FCP.CoreEstimate.realCutoff_symmetric bracket bracket_smooth
  have h2 := bracket_inner
  have h3 := rot_cutoff D bracket bracket_smooth bracket_angular
  obtain ⟨Y, hY⟩ : ∃ Y : Module.End ℂ (SmoothCore 2), ∀ f, realCutoff bracket bracket_smooth f = Y f := ⟨realCutoff bracket bracket_smooth, fun _ => rfl⟩
  refine ⟨Y, fun f g => ?_, fun f => ?_, fun c d f => ?_⟩
  · rw [← hY, ← hY]; exact h1 f g
  · rw [← hY]; exact h2 f
  · rw [← hY, ← hY]; exact (h3 c d f).symm

theorem nice_bracket (f : SmoothCore 2) : Nice (fun x => bracket x * ‖f x‖ ^ 2) := nice_mul_sq bracket_smooth.continuous f
end Weight

/-- **The linear bound on the whole heavy space.** -/
theorem heavy_bound : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (o i a b a' b' : Fin 9), Axes o a b a' b' → i ≠ o → ∀ f ∈ heavy o i a b a' b',
    c * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ (M).coreForm f + C * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := class_bound
  refine ⟨c, C + c, hc, by positivity, fun o i a b a' b' hax hio f ⟨W, ⟨hfin, hW, hL⟩, hf⟩ => ?_⟩
  have h7 : ∫ x, ‖x‖ * ‖f x‖ ^ 2 ≤ ∫ x, bracket x * ‖f x‖ ^ 2 :=
    integral_mono (nice_volume (nice_weight f)) (nice_volume (nice_bracket f)) fun x => mul_le_mul_of_nonneg_right (bracket_ge x) (sq_nonneg _)
  obtain ⟨H, -, hHs, hHf, hHr⟩ := exists_hamiltonian M
  obtain ⟨Y, hYs, hYf, hYr⟩ := exists_weight M
  have key := FCP.MixedTypes.shifted_nonneg (J := rot M) coreToL2 coreToL2_injective rot_symmetric W hW H Y hHs hYs hHr hYr (C + c) c (fun U hUW hU h0 => by
      obtain ⟨v, hv, hv0, w, N, hN, h1, h2, h3⟩ := hL U hUW hU h0
      refine ⟨v, hv, hv0, ?_⟩
      have hle : generated (rot M) (fun _ => True) {v} ≤ W := generated_le (Set.singleton_subset_iff.mpr (hUW hv)) hW
      have h4 := h {v} o i a b a' b' N hN ⟨hax, hio, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact ⟨w, h1⟩,
        fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact h2, Submodule.finiteDimensional_of_le hle,
        fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact h3⟩ v (mem_generated _ _ _ rfl)
      have h5 : ∫ x, bracket x * ‖v x‖ ^ 2 ≤ (∫ x, ‖v x‖ ^ 2) + ∫ x, ‖x‖ * ‖v x‖ ^ 2 := by
        rw [← integral_add (nice_volume (nice_sq v)) (nice_volume (nice_weight v))]
        refine integral_mono (nice_volume (nice_bracket v)) ((nice_volume (nice_sq v)).add (nice_volume (nice_weight v))) fun x => ?_
        change bracket x * ‖v x‖ ^ 2 ≤ ‖v x‖ ^ 2 + ‖x‖ * ‖v x‖ ^ 2
        have := mul_le_mul_of_nonneg_right (bracket_le x) (sq_nonneg ‖v x‖)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hc.le
      rw [hHf, hYf, coreToL2_norm_sq]; linarith) f hf
  rw [hHf, hYf, coreToL2_norm_sq] at key
  have h8 := mul_le_mul_of_nonneg_left h7 hc.le
  linarith

/-- **Heavy core functions with bounded energy and norm form a totally bounded set.** -/
theorem heavy_totallyBounded {o i a b a' b' : Fin 9} (hax : Axes o a b a' b') (hio : i ≠ o) (E B : ℝ) :
    TotallyBounded (coreToL2 '' {f : SmoothCore 2 | f ∈ heavy o i a b a' b' ∧ (M).coreForm f ≤ E ∧ ∫ x, ‖f x‖ ^ 2 ≤ B ^ 2}) := by
  obtain ⟨c, C, hc, hC, h⟩ := heavy_bound
  let S := {f : SmoothCore 2 | f ∈ heavy o i a b a' b' ∧ (M).coreForm f ≤ E ∧ ∫ x, ‖f x‖ ^ 2 ≤ B ^ 2}
  have hm : ∀ f : S, ∫ x, ‖x‖ * ‖(f : SmoothCore 2) x‖ ^ 2 ≤ |E + C * B ^ 2| / c := fun f => by
    have h7 := h o i a b a' b' hax hio f f.2.1
    have h8 := mul_le_mul_of_nonneg_left f.2.2.2 hC
    rw [le_div_iff₀ hc, mul_comm]
    linarith [le_abs_self (E + C * B ^ 2), f.2.2.1]
  set D := |E + C * B ^ 2| / c with hD
  have hK := K_nonneg
  have ht := OAI.BFSSSliceSobolev.core_linear_moment_totallyBounded (F := Fermion 2) (fun f : S => (f : SmoothCore 2))
    (Real.toNNReal (√(2 * (|E| + K * D)))) (Real.toNNReal |B|) (Real.toNNReal D) (fun f => ?_) (fun f => ?_)
    (fun f => (hm f).trans (Real.le_coe_toNNReal D))
  · have e : Set.range (fun f : S => OAI.BFSSSliceSobolev.toL2 (volume : Measure (Boson 2)) (f : SmoothCore 2)) = coreToL2 '' S := by
      ext u
      exact ⟨fun ⟨f, hf⟩ => ⟨f, f.2, hf⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩
    rw [e] at ht; exact ht
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) (Real.le_coe_toNNReal _)
    rw [gradient_sq]
    have h1 := kin_le f
    have h2 := mul_le_mul_of_nonneg_left (hm f) hK
    linarith [f.2.2.1, le_abs_self E]
  · refine le_trans ((sq_le_sq₀ (norm_nonneg _) (abs_nonneg B)).mp ?_) (Real.le_coe_toNNReal _)
    rw [OAI.BFSSSliceSobolev.toL2_norm_sq, sq_abs]; exact f.2.2.2

#print axioms heavy_totallyBounded
#print axioms good_sup
#print axioms exists_hamiltonian
#print axioms heavy_bound
end
end FCP.HeavySpace
