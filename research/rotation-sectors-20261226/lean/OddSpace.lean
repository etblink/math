import OddClass
import HeavySpectrum
import HeavySplit

/-! LOCAL CANDIDATE, not qualified. Obligation D6 of `PROOF_OBLIGATION_ODD`, first part: the space of gauge-invariant core functions of odd type, and the consequences of `odd_class_bound` on it.

`odd` consists of the core functions lying in a finite-dimensional rotation-stable space, every nonzero stable subspace of which contains a nonzero highest-weight vector of type `(ℓ,0,0,0)` with `ℓ` odd. The arguments are those of `HeavySpace`, `HeavySpectrum` and `HeavySplit` (CLA3, CLA4) with other equations. -/
set_option autoImplicit false

namespace FCP.OddSpace
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.ValleyForm FCP.ValleyBound FCP.CellBound FCP.ClassBound FCP.TypeStates FCP.LowEnergy FCP.HeavySplit FCP.HeavySpectrum FCP.FormSpectrum
open FCP.HeavySpace (bracket_ge bracket_le nice_bracket exists_hamiltonian exists_weight)

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
attribute [local irreducible] FCP.CoreRotation.rotation

section Equations
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A highest-weight vector of type `(ℓ,0,0,0)`, `ℓ` odd. -/
def OddHW (J : Fin 9 → Fin 9 → Module.End ℂ V) (v : V) : Prop := ∃ ℓ : ℤ, Odd ℓ ∧ J 8 7 v = (ℓ : ℂ) • v ∧
  (∀ k, k ≠ 8 → k ≠ 7 → J 8 k v = (-Complex.I) • J 7 k v) ∧ ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → J i j v = 0

/-- Its equations. -/
def equations (J : Fin 9 → Fin 9 → Module.End ℂ V) (k : {ℓ : ℤ // Odd ℓ}) : Submodule ℂ (Module.End ℂ V) :=
  Submodule.span ℂ ({J 8 7 - (((k : ℤ) : ℂ)) • 1} ∪ {A | ∃ l, l ≠ 8 ∧ l ≠ 7 ∧ A = J 8 l + Complex.I • J 7 l} ∪ {A | ∃ i j, i ≠ 8 ∧ i ≠ 7 ∧ j ≠ 8 ∧ j ≠ 7 ∧ A = J i j})

theorem equations_iff (J : Fin 9 → Fin 9 → Module.End ℂ V) (v : V) : (∃ k, ∀ A ∈ equations J k, A v = 0) ↔ OddHW J v := by
  constructor
  · rintro ⟨⟨ℓ, hℓ⟩, h⟩
    refine ⟨ℓ, hℓ, ?_, fun l h1 h2 => ?_, fun i j a b c d => ?_⟩
    · exact sub_eq_zero.mp (h _ (Submodule.subset_span (Or.inl (Or.inl rfl))))
    · have h3 : J 8 l v + Complex.I • J 7 l v = 0 := h _ (Submodule.subset_span (Or.inl (Or.inr ⟨l, h1, h2, rfl⟩)))
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h3
    · exact h _ (Submodule.subset_span (Or.inr ⟨i, j, a, b, c, d, rfl⟩))
  · rintro ⟨ℓ, hℓ, h1, h2, h3⟩
    refine ⟨⟨ℓ, hℓ⟩, fun A hA => ?_⟩
    refine Submodule.span_induction (p := fun A _ => A v = 0) ?_ rfl ?_ ?_ hA
    · rintro A ((rfl | ⟨l, h4, h5, rfl⟩) | ⟨i, j, a, b, c, d, rfl⟩)
      · exact sub_eq_zero.mpr h1
      · change J 8 l v + Complex.I • J 7 l v = 0
        rw [h2 l h4 h5, neg_smul, neg_add_cancel]
      · exact h3 i j a b c d
    · intro A B _ _ hA hB; rw [LinearMap.add_apply, hA, hB, add_zero]
    · intro r A _ hA; rw [LinearMap.smul_apply, hA, smul_zero]

theorem equations_stable (J : Fin 9 → Fin 9 → Module.End ℂ V) (S : Submodule ℂ V) (hS : Stable (J) (fun _ => True) S) (k : {ℓ : ℤ // Odd ℓ}) : ∀ A ∈ equations J k, ∀ v ∈ S, A v ∈ S := fun A hA v hv => by
  have st : ∀ c d, J c d v ∈ S := fun c d => hS c d trivial trivial v hv
  refine Submodule.span_induction (p := fun A _ => A v ∈ S) ?_ S.zero_mem ?_ ?_ hA
  · rintro A ((rfl | ⟨l, h4, h5, rfl⟩) | ⟨i, j, a, b, c, d, rfl⟩)
    · exact S.sub_mem (st _ _) (S.smul_mem _ hv)
    · exact S.add_mem (st _ _) (S.smul_mem _ (st _ _))
    · exact st _ _
  · intro A B _ _ hA hB; exact S.add_mem hA hB
  · intro r A _ hA; exact S.smul_mem r hA

theorem equations_comm (J : Fin 9 → Fin 9 → Module.End ℂ V) (T : Module.End ℂ V) (hT : ∀ c d f, T (J c d f) = J c d (T f)) (k : {ℓ : ℤ // Odd ℓ}) : ∀ A ∈ equations J k, ∀ v, T (A v) = A (T v) := fun A hA v => by
  refine Submodule.span_induction (p := fun A _ => T (A v) = A (T v)) ?_ (map_zero T) ?_ ?_ hA
  · rintro A ((rfl | ⟨l, h4, h5, rfl⟩) | ⟨i, j, a, b, c, d, rfl⟩)
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hT]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hT]
    · exact hT i j v
  · intro A B _ _ hA hB; rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hA, hB]
  · intro r A _ hA; rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hA]

end Equations

/-- **Core functions of odd type.** -/
def odd : Submodule ℂ (SmoothCore 2) where
  carrier := {f | ∃ W : Submodule ℂ (SmoothCore 2), FiniteDimensional ℂ W ∧ Stable (rot M) (fun _ => True) W ∧ Meets (rot M) (equations (rot M)) W ∧ f ∈ W}
  zero_mem' := ⟨⊥, inferInstance, fun c d _ _ w hw => by rw [(Submodule.mem_bot ℂ).mp hw, map_zero]; exact Submodule.zero_mem _, fun U hU _ h0 => absurd (le_bot_iff.mp hU) h0, Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨W₁, f1, s1, m1, hf⟩ ⟨W₂, f2, s2, m2, hg⟩
    refine ⟨W₁ ⊔ W₂, inferInstance, fun c d _ _ w hw => ?_, fun U hU hs h0 => ?_, Submodule.add_mem_sup hf hg⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]; exact Submodule.add_mem_sup (s1 c d trivial trivial x hx) (s2 c d trivial trivial y hy)
    · exact FCP.MixedTypes.meets_sup coreToL2 coreToL2_injective rot_symmetric s1 s2 (equations (rot M)) (equations_stable (rot M)) m1 m2 U hU hs h0
  smul_mem' := fun r _ ⟨W, a, b, c, h⟩ => ⟨W, a, b, c, W.smul_mem r h⟩

theorem odd_iff (f : SmoothCore 2) : f ∈ odd ↔ ∃ W : Submodule ℂ (SmoothCore 2), FiniteDimensional ℂ W ∧ Stable (rot M) (fun _ => True) W ∧ Meets (rot M) (equations (rot M)) W ∧ f ∈ W := Iff.rfl

theorem odd_map (T : Module.End ℂ (SmoothCore 2)) (hT : ∀ c d f, T (rot M c d f) = rot M c d (T f)) {f : SmoothCore 2} (hf : f ∈ odd) : T f ∈ odd :=
  map_mem coreToL2_injective rot_symmetric (equations_comm (rot M) T hT) hT _ odd_iff hf

/-- **Gauge-invariant core functions of odd type.** -/
def oddPhysical : Submodule ℂ (SmoothCore 2) := odd ⊓ (G).invariantCore

theorem hw_eigen {N : ℕ} {J : Fin 9 → Fin 9 → Module.End ℂ (SmoothCore N)} {v : SmoothCore N} (h : OddHW J v) : ∃ ℓ : ℤ, Odd ℓ ∧ J 8 7 v = (ℓ : ℂ) • v := let ⟨ℓ, a, b, _⟩ := h; ⟨ℓ, a, b⟩
theorem hw_raise {N : ℕ} {J : Fin 9 → Fin 9 → Module.End ℂ (SmoothCore N)} {v : SmoothCore N} (h : OddHW J v) : ∀ k, k ≠ 8 → k ≠ 7 → J 8 k v = (-Complex.I) • J 7 k v := let ⟨_, _, _, c, _⟩ := h; c
theorem hw_zero {N : ℕ} {J : Fin 9 → Fin 9 → Module.End ℂ (SmoothCore N)} {v : SmoothCore N} (h : OddHW J v) : ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → J i j v = 0 := let ⟨_, _, _, _, d⟩ := h; d

theorem oddType_of {v : SmoothCore 2} (h : OddHW (rot M) v) (hG : v ∈ (G).invariantCore) : FCP.OddClass.OddType v := ⟨hw_eigen h, hw_raise h, hw_zero h, hG⟩

/-- The bound for the module generated by one vector, with the smooth weight. -/
theorem one_vector {c C : ℝ} (hc : 0 < c) (h : ∀ X : Set (SmoothCore 2), (∀ v ∈ X, FCP.OddClass.OddType v) → FiniteDimensional ℂ (generated (rot M) (fun _ => True) X) → ∀ f ∈ generated (rot M) (fun _ => True) X, c * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ (M).coreForm f + C * ∫ x, ‖f x‖ ^ 2)
    {W : Submodule ℂ (SmoothCore 2)} (hfin : FiniteDimensional ℂ W) (hW : Stable (rot M) (fun _ => True) W) {v : SmoothCore 2} (hv : v ∈ W) (ht : FCP.OddClass.OddType v) :
    c * (∫ x, FCP.HeavySpace.bracket x * ‖v x‖ ^ 2) ≤ (M).coreForm v + (C + c) * ∫ x, ‖v x‖ ^ 2 := by
  have hle : generated (rot M) (fun _ => True) {v} ≤ W := generated_le (Set.singleton_subset_iff.mpr hv) hW
  have h4 := h {v} (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact ht) (Submodule.finiteDimensional_of_le hle) v (mem_generated _ _ _ rfl)
  have h5 : ∫ x, FCP.HeavySpace.bracket x * ‖v x‖ ^ 2 ≤ (∫ x, ‖v x‖ ^ 2) + ∫ x, ‖x‖ * ‖v x‖ ^ 2 := by
    rw [← integral_add (nice_volume (nice_sq v)) (nice_volume (nice_weight v))]
    refine integral_mono (nice_volume (nice_bracket v)) ((nice_volume (nice_sq v)).add (nice_volume (nice_weight v))) fun x => ?_
    change FCP.HeavySpace.bracket x * ‖v x‖ ^ 2 ≤ ‖v x‖ ^ 2 + ‖x‖ * ‖v x‖ ^ 2
    have := mul_le_mul_of_nonneg_right (bracket_le x) (sq_nonneg ‖v x‖)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hc.le
  linarith

/-- **The linear bound on the whole space.** -/
theorem space_bound : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ f ∈ oddPhysical, c * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ (M).coreForm f + C * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := FCP.OddClass.odd_class_bound
  refine ⟨c, C + c, hc, by positivity, fun f ⟨⟨W₀, hfin₀, hW₀, hL₀, hf₀⟩, hfG⟩ => ?_⟩
  let W : Submodule ℂ (SmoothCore 2) := W₀ ⊓ (G).invariantCore
  have hfin : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le inf_le_left
  have hW : Stable (rot M) (fun _ => True) W := fun c d _ _ w hw => ⟨hW₀ c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩
  have hf : f ∈ W := ⟨hf₀, hfG⟩
  have h7 : ∫ x, ‖x‖ * ‖f x‖ ^ 2 ≤ ∫ x, FCP.HeavySpace.bracket x * ‖f x‖ ^ 2 :=
    integral_mono (nice_volume (nice_weight f)) (nice_volume (nice_bracket f)) fun x => mul_le_mul_of_nonneg_right (bracket_ge x) (sq_nonneg _)
  obtain ⟨H, -, hHs, hHf, hHr⟩ := exists_hamiltonian M
  obtain ⟨Y, hYs, hYf, hYr⟩ := exists_weight M
  have hm : ∀ U ≤ W, Stable (rot M) (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ c * (inner ℂ (coreToL2 (Y v)) (coreToL2 v)).re ≤ (inner ℂ (coreToL2 (H v)) (coreToL2 v)).re + (C + c) * ‖coreToL2 v‖ ^ 2 := fun U hUW hU h0 => by
    obtain ⟨v, hv, hv0, hk⟩ := hL₀ U (hUW.trans inf_le_left) hU h0
    refine ⟨v, hv, hv0, ?_⟩
    rw [hHf, hYf, coreToL2_norm_sq]
    exact one_vector hc h hfin hW (hUW hv) (oddType_of ((equations_iff (rot M) v).mp hk) (hUW hv).2)
  have key := FCP.MixedTypes.shifted_nonneg (J := rot M) coreToL2 coreToL2_injective rot_symmetric W hW H Y hHs hYs hHr hYr (C + c) c hm f hf
  rw [hHf, hYf, coreToL2_norm_sq] at key
  have h8 := mul_le_mul_of_nonneg_left h7 hc.le
  linarith

/-- **Compactness at bounded energy.** -/
theorem totallyBounded (E B : ℝ) : TotallyBounded (coreToL2 '' {f : SmoothCore 2 | f ∈ oddPhysical ∧ (M).coreForm f ≤ E ∧ ∫ x, ‖f x‖ ^ 2 ≤ B ^ 2}) := by
  obtain ⟨c, C, hc, hC, h⟩ := space_bound
  let S := {f : SmoothCore 2 | f ∈ oddPhysical ∧ (M).coreForm f ≤ E ∧ ∫ x, ‖f x‖ ^ 2 ≤ B ^ 2}
  have hm : ∀ f : S, ∫ x, ‖x‖ * ‖(f : SmoothCore 2) x‖ ^ 2 ≤ |E + C * B ^ 2| / c := fun f => by
    have h7 := h f f.2.1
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

#print axioms odd_map
#print axioms space_bound
#print axioms totallyBounded
end
end FCP.OddSpace
