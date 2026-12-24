import Approximation

/-! LOCAL CANDIDATE, not qualified. Finite-type functions split into a heavy part and a part orthogonal to every heavy function, for the inner product and for the form.

Gauge invariance is kept: rotations preserve the gauge-invariant core. The only algebra used: a linear map commuting with the rotations sends highest-weight vectors
to highest-weight vectors, and is injective on the orthogonal complement of its kernel. No classification of representations is used. -/
set_option autoImplicit false

namespace FCP.HeavySplit
noncomputable section
open FCP.WeightRestriction

section Abstract
variable {ι κ V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every nonzero stable subspace of `W` contains a nonzero vector killed by one of the families `R k`. -/
def Meets (J : ι → ι → Module.End ℂ V) (R : κ → Submodule ℂ (Module.End ℂ V)) (W : Submodule ℂ V) : Prop :=
  ∀ U ≤ W, Stable J (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ ∃ k, ∀ A ∈ R k, A v = 0

/-- The part of `W` orthogonal to the kernel of `T`. -/
def co (e : V →ₗ[ℂ] E) (T : Module.End ℂ V) (W : Submodule ℂ V) : Submodule ℂ V := W ⊓ ((W ⊓ LinearMap.ker T).map e)ᗮ.comap e

variable {J : ι → ι → Module.End ℂ V} {e : V →ₗ[ℂ] E} (he : Function.Injective e)
  (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) {T : Module.End ℂ V} {W : Submodule ℂ V}

include he in
theorem co_inj {v : V} (hv : v ∈ co e T W) (h : T v = 0) : v = 0 :=
  he (by rw [inner_self_eq_zero.mp (hv.2 _ ⟨v, ⟨hv.1, h⟩, rfl⟩ : inner ℂ (e v) (e v) = 0), map_zero])

theorem co_cover [FiniteDimensional ℂ W] {w : V} (hw : w ∈ W) : ∃ s ∈ co e T W, T s = T w ∧ T (w - s) = 0 := by
  let P := (W ⊓ LinearMap.ker T).map e
  have : FiniteDimensional ℂ (W ⊓ LinearMap.ker T : Submodule ℂ V) := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  obtain ⟨g, hg, h1⟩ := (P.orthogonalProjectionOnto (e w)).2
  have h2 : T g = 0 := hg.2
  refine ⟨w - g, ⟨W.sub_mem hw hg.1, ?_⟩, by rw [map_sub, h2, sub_zero], by rw [sub_sub_cancel, h2]⟩
  change e (w - g) ∈ Pᗮ
  rw [map_sub, h1]; exact P.sub_starProjection_mem_orthogonal (e w)

variable (hT : ∀ a b f, T (J a b f) = J a b (T f))

include hs hT in
theorem co_stable (hW : Stable J (fun _ => True) W) : Stable J (fun _ => True) (co e T W) := fun a b _ _ w hw => by
  refine ⟨hW a b trivial trivial w hw.1, fun y hy => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hy
  rw [← hs]
  exact hw.2 _ ⟨_, ⟨hW a b trivial trivial g hg.1, by
    change T (J a b g) = 0
    rw [hT, show T g = 0 from hg.2, map_zero]⟩, rfl⟩

variable {R : κ → Submodule ℂ (Module.End ℂ V)} (hR : ∀ S : Submodule ℂ V, Stable J (fun _ => True) S → ∀ k, ∀ A ∈ R k, ∀ v ∈ S, A v ∈ S)
  (hRT : ∀ k, ∀ A ∈ R k, ∀ v, T (A v) = A (T v))

include he hs hT hRT in
/-- **Images.** -/
theorem meets_map [FiniteDimensional ℂ W] (hW : Stable J (fun _ => True) W) (m : Meets J R W) : Meets J R (W.map T) := fun U hU hUs h0 => by
  let S := co e T W ⊓ U.comap T
  have hS : Stable J (fun _ => True) S := fun a b _ _ w hw => ⟨co_stable hs hT hW a b trivial trivial w hw.1, by
    change T (J a b w) ∈ U
    rw [hT]; exact hUs a b trivial trivial _ hw.2⟩
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨w, hw, rfl⟩ := hU hu
  obtain ⟨s, h1, h2, -⟩ := co_cover (e := e) (T := T) hw
  have hS0 : S ≠ ⊥ := fun h => hu0 (by
    have h3 : s ∈ S := ⟨h1, by change T s ∈ U; rw [h2]; exact hu⟩
    rw [h, Submodule.mem_bot] at h3
    rw [← h2, h3, map_zero])
  obtain ⟨v, hv, hv0, k, hk⟩ := m S (fun w hw => hw.1.1) hS hS0
  exact ⟨T v, hv.2, fun h => hv0 (co_inj he hv.1 h), k, fun A hA => by rw [← hRT k A hA, hk A hA, map_zero]⟩

include he hT hR hRT in
/-- **Inverse images.** -/
theorem meets_co {W' : Submodule ℂ V} (hle : ∀ w ∈ W, T w ∈ W') (m : Meets J R W') : Meets J R (co e T W) := fun U hU hUs h0 => by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨_, ⟨v, hv, rfl⟩, hv0, k, hk⟩ := m (U.map T) (by rintro _ ⟨w, hw, rfl⟩; exact hle w (hU hw).1)
    (by rintro a b - - _ ⟨w, hw, rfl⟩; exact ⟨J a b w, hUs a b trivial trivial w hw, hT a b w⟩)
    fun h => hu0 (co_inj he (hU hu) ((Submodule.mem_bot ℂ).mp (h ▸ Submodule.mem_map_of_mem hu)))
  exact ⟨v, hv, fun h => hv0 (by rw [h, map_zero]), k, fun A hA => co_inj he (hU (hR U hUs k A hA v hv)) (by rw [hRT k A hA, hk A hA])⟩

include he hs in
/-- The orthogonal projection onto a stable space, as an operator on `V`. -/
theorem exists_projection (W' : Submodule ℂ V) [FiniteDimensional ℂ W'] (hW : Stable J (fun _ => True) W') : ∃ T : Module.End ℂ V, (∀ v, T v ∈ W') ∧
    (∀ g ∈ W', ∀ v, inner ℂ (e g) (e v) = inner ℂ (e g) (e (T v))) ∧ ∀ a b f, T (J a b f) = J a b (T f) := by
  let P := W'.map e
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  let s : W' ≃ₗ[ℂ] P := Submodule.equivMapOfInjective e he W'
  let T : Module.End ℂ V := W'.subtype.comp (s.symm.toLinearMap.comp ((P.orthogonalProjectionOnto : E →L[ℂ] P).toLinearMap.comp e))
  have eT : ∀ v, e (T v) = (P.orthogonalProjectionOnto (e v) : E) := fun v => congrArg Subtype.val (s.apply_symm_apply (P.orthogonalProjectionOnto (e v)))
  have h1 : ∀ v, T v ∈ W' := fun v => (s.symm (P.orthogonalProjectionOnto (e v))).2
  have h2 : ∀ g ∈ W', ∀ v, inner ℂ (e g) (e v) = inner ℂ (e g) (e (T v)) := fun g hg v => by
    rw [eT]; exact (P.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨e g, Submodule.mem_map_of_mem hg⟩ : P) (e v)).symm
  refine ⟨T, h1, h2, fun a b f => ?_⟩
  have hd : T (J a b f) - J a b (T f) ∈ W' := W'.sub_mem (h1 _) (hW a b trivial trivial _ (h1 _))
  refine sub_eq_zero.mp (he ?_)
  rw [map_zero]
  have h3 : ∀ d ∈ W', inner ℂ (e d) (e (T (J a b f) - J a b (T f))) = (0 : ℂ) := fun d hd => by
    rw [map_sub, inner_sub_right, ← h2 _ hd, ← hs, ← hs, ← h2 _ (hW a b trivial trivial _ hd), sub_self]
  exact inner_self_eq_zero.mp (h3 _ hd)

include he hs hR in
/-- **Splitting.** Let `X` be the set of vectors lying in a finite-dimensional stable space with property `Meets`. A vector of a finite-dimensional stable space `W`
is the sum of a vector in `W`, in such a space, and a vector of `W` orthogonal to `X`. -/
theorem split (hRT : ∀ T : Module.End ℂ V, (∀ a b f, T (J a b f) = J a b (T f)) → ∀ k, ∀ A ∈ R k, ∀ v, T (A v) = A (T v)) (H : Submodule ℂ V)
    (hH : ∀ f, f ∈ H ↔ ∃ G : Submodule ℂ V, FiniteDimensional ℂ G ∧ Stable J (fun _ => True) G ∧ Meets J R G ∧ f ∈ G)
    [FiniteDimensional ℂ W] (hW : Stable J (fun _ => True) W) {f : V} (hf : f ∈ W) :
    ∃ a ∈ W ⊓ H, ∃ b ∈ W, f = a + b ∧ ∀ g ∈ H, inner ℂ (e g) (e b) = (0 : ℂ) := by
  have hHs : Stable J (fun _ => True) H := fun a b _ _ w hw => by
    obtain ⟨G, h1, h2, h3, h4⟩ := (hH w).mp hw
    exact (hH _).mpr ⟨G, h1, h2, h3, h2 a b trivial trivial w h4⟩
  have : FiniteDimensional ℂ (W ⊓ H : Submodule ℂ V) := Submodule.finiteDimensional_of_le inf_le_left
  let P := (W ⊓ H).map e
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  let L : Submodule ℂ V := W ⊓ Pᗮ.comap e
  have : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le inf_le_left
  have hL : Stable J (fun _ => True) L := fun a b _ _ w hw => by
    refine ⟨hW a b trivial trivial w hw.1, fun y hy => ?_⟩
    obtain ⟨g, hg, rfl⟩ := hy
    rw [← hs]; exact hw.2 _ ⟨_, ⟨hW a b trivial trivial g hg.1, hHs a b trivial trivial g hg.2⟩, rfl⟩
  obtain ⟨a, ha, h1⟩ := (P.orthogonalProjectionOnto (e f)).2
  have hb : f - a ∈ L := ⟨W.sub_mem hf ha.1, by
    change e (f - a) ∈ Pᗮ
    rw [map_sub, h1]; exact P.sub_starProjection_mem_orthogonal (e f)⟩
  refine ⟨a, ha, f - a, hb.1, (add_sub_cancel _ _).symm, fun g hg => ?_⟩
  obtain ⟨G, f1, s1, m1, hgG⟩ := (hH g).mp hg
  obtain ⟨T, t1, t2, t3⟩ := exists_projection he hs G s1
  have hm := meets_co (W := L) he t3 hR (hRT T t3) (fun w _ => t1 w) m1
  have hfin : FiniteDimensional ℂ (co e T L) := Submodule.finiteDimensional_of_le (S₂ := L) inf_le_left
  -- `co e T L` is contained in `W ⊓ H` and orthogonal to it
  have h0 : ∀ v ∈ co e T L, v = 0 := fun v hv => by
    have h2 : v ∈ H := (hH v).mpr ⟨_, hfin, co_stable hs t3 hL, hm, hv⟩
    exact he (by rw [inner_self_eq_zero.mp (hv.1.2 _ ⟨v, ⟨hv.1.1, h2⟩, rfl⟩ : inner ℂ (e v) (e v) = 0), map_zero])
  obtain ⟨s, h3, h4, -⟩ := co_cover (e := e) (T := T) hb
  rw [t2 g hgG, ← h4, h0 s h3, map_zero, map_zero, inner_zero_right]

include he hs in
/-- Operators commuting with `J` preserve the set `X`. -/
theorem map_mem (hRT : ∀ k, ∀ A ∈ R k, ∀ v, T (A v) = A (T v)) (hT : ∀ a b f, T (J a b f) = J a b (T f)) (H : Submodule ℂ V)
    (hH : ∀ f, f ∈ H ↔ ∃ G : Submodule ℂ V, FiniteDimensional ℂ G ∧ Stable J (fun _ => True) G ∧ Meets J R G ∧ f ∈ G) {f : V} (hf : f ∈ H) : T f ∈ H := by
  obtain ⟨W, h1, h2, h3, hf⟩ := (hH f).mp hf
  refine (hH _).mpr ⟨W.map T, inferInstance, ?_, meets_map he hs hT hRT h2 h3, Submodule.mem_map_of_mem hf⟩
  rintro c d - - _ ⟨w, hw, rfl⟩
  exact ⟨_, h2 c d trivial trivial w hw, hT c d w⟩

theorem of_subtype {S : Submodule ℂ V} {T : V → V} (h : ∀ g : S, T g.val ∈ S) {f : V} (hf : f ∈ S) : T f ∈ S := h ⟨f, hf⟩

/-- A subspace stable under the planes containing one axis is stable. -/
theorem stable_of_planes [DecidableEq ι] (hJ : Rotations J) (p : ι) (S : Submodule ℂ V) (h : ∀ i, i ≠ p → ∀ f ∈ S, J i p f ∈ S) : Stable J (fun _ => True) S := by
  have hz : ∀ j, J j j = 0 := fun j => by
    have h1 := hJ.anti j j
    have h2 : (2 : ℂ) • J j j = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h8 : ∀ i, ∀ f ∈ S, J i p f ∈ S := fun i f hf => by
    by_cases hi : i = p
    · rw [hi, hz, LinearMap.zero_apply]; exact Submodule.zero_mem _
    · exact h i hi f hf
  have h8' : ∀ i, ∀ f ∈ S, J p i f ∈ S := fun i f hf => by
    rw [hJ.anti i p, LinearMap.neg_apply]; exact Submodule.neg_mem _ (h8 i f hf)
  rintro i j - - f hf
  by_cases hi : i = p
  · rw [hi]; exact h8' j f hf
  by_cases hj : j = p
  · rw [hj]; exact h8 i f hf
  by_cases hij : i = j
  · rw [hij, hz, LinearMap.zero_apply]; exact Submodule.zero_mem _
  -- `[J_ip, J_pj] = -i J_ij`
  have h := congrArg (fun T : Module.End ℂ V => Complex.I • T f) (hJ.comm i p p j)
  rw [ite_eq_left rfl, ite_eq_right hi, ite_eq_right (Ne.symm hj), ite_eq_right hij] at h
  have h2 : Complex.I • (J i p (J p j f) - J p j (J i p f)) = Complex.I • ((-Complex.I) • (J i j f - 0 - 0 + 0)) := h
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_zero, sub_zero, add_zero] at h2
  rw [← h2]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h8 i _ (h8' j f hf)) (h8' j _ (h8 i f hf)))
end Abstract

section Core
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.SliceTypeBound FCP.TypeStates FCP.HeavySpace FCP.FiniteCore

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-- `J_i8` preserves gauge invariance: differentiate the group action. -/
theorem plane_invariant (i : Fin 9) (hi : i ≠ 8) (f : SmoothCore 2) (hf : f ∈ (G).invariantCore) : FCP.CoreRotation.rotation M i 8 f ∈ (G).invariantCore := by
  have h : FCP.ZeroModeInvariance.gen i f ∈ (G).invariantCore := by
    refine FCP.Approximation.mem_invariantCore _ fun g x => ?_
    have h1 := FCP.ZeroModeInvariance.action_deriv_zero i hi f ((G).boson g x)
    let L : Fermion 2 →L[ℝ] Fermion 2 := ((G).fermion g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (FCP.ZeroModeInvariance.action_deriv_zero i hi f x)
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    exact (G).invariantCore_equivariant ⟨_, FCP.BFSSP3AuxHardyG18HBD26.pairedPlaneCoreAction_mem_invariantCore i t hf⟩ g x
  have h3 := Submodule.smul_mem _ (-Complex.I) h
  have h4 : (-Complex.I) • FCP.ZeroModeInvariance.gen i f = FCP.CoreRotation.rotation M i 8 f := by
    change (-Complex.I) • (Complex.I • FCP.CoreRotation.rotation M i 8 f) = _
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rwa [h4] at h3

attribute [local irreducible] FCP.CoreRotation.rotation

theorem rot_invariant : Stable (rot M) (fun _ => True) (G).invariantCore :=
  stable_of_planes (FCP.FrameField.rot_rotations M) 8 _ fun i hi f hf => by rw [rot_eq _ hi]; exact plane_invariant i hi f hf

variable {o i a b a' b' : Fin 9}

theorem heavy_iff (f : SmoothCore 2) : f ∈ heavy o i a b a' b' ↔ ∃ W : Submodule ℂ (SmoothCore 2), FiniteDimensional ℂ W ∧ Stable (rot M) (fun _ => True) W ∧
    Meets (rot M) (equations o i a b a' b') W ∧ f ∈ W := by
  have e : ∀ W, Meets (rot M) (equations o i a b a' b') W ↔ ∀ U ≤ W, Stable (rot M) (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ HW o i a b a' b' v := fun W =>
    forall_congr' fun U => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => exists_congr fun v =>
      and_congr_right fun _ => and_congr_right fun _ => equations_iff v
  constructor
  · rintro ⟨W, ⟨h1, h2, h3⟩, hf⟩; exact ⟨W, h1, h2, (e W).mpr h3, hf⟩
  · rintro ⟨W, h1, h2, h3, hf⟩; exact ⟨W, ⟨h1, h2, (e W).mp h3⟩, hf⟩

/-- Operators commuting with the rotations commute with the highest-weight equations. -/
theorem equations_comm (T : Module.End ℂ (SmoothCore 2)) (hT : ∀ c d f, T (rot M c d f) = rot M c d (T f)) (k : ℂ × {N : ℝ // 3 ≤ N}) :
    ∀ A ∈ equations o i a b a' b' k, ∀ v, T (A v) = A (T v) := fun A hA v => by
  refine Submodule.span_induction (p := fun A _ => T (A v) = A (T v)) ?_ (map_zero T) ?_ ?_ hA
  · rintro A ((rfl | ⟨l, h4, h5, rfl⟩) | rfl)
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hT]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hT]
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_add, map_smul, hT]
  · intro A B _ _ hA hB; rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hA, hB]
  · intro r A _ hA; rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hA]

/-- Operators commuting with the rotations preserve the heavy space. -/
theorem heavy_map (T : Module.End ℂ (SmoothCore 2)) (hT : ∀ c d f, T (rot M c d f) = rot M c d (T f)) {f : SmoothCore 2} (hf : f ∈ heavy o i a b a' b') :
    T f ∈ heavy o i a b a' b' := map_mem coreToL2_injective rot_symmetric (equations_comm T hT) hT _ heavy_iff hf

/-- Gauge-invariant heavy core functions. -/
def physical (o i a b a' b' : Fin 9) : Submodule ℂ (SmoothCore 2) := heavy o i a b a' b' ⊓ (G).invariantCore

set_option maxRecDepth 4096 in
/-- **The split.** A gauge-invariant core function of finite type is a gauge-invariant heavy function plus a function orthogonal to all heavy functions, in `L²` and
for the charge form. -/
theorem heavy_split {φ : SmoothCore 2} (hφ : φ ∈ fin) (hG : φ ∈ (G).invariantCore) : ∃ f ∈ physical o i a b a' b', ∃ g : SmoothCore 2, φ = f + g ∧
    ∀ k ∈ heavy o i a b a' b', inner ℂ (coreToL2 k) (coreToL2 g) = (0 : ℂ) ∧
      ∑ α, inner ℂ (coreToL2 ((M).charge α k)) (coreToL2 ((M).charge α g)) = (0 : ℂ) := by
  obtain ⟨W, h1, h2, h3⟩ := hφ
  have : FiniteDimensional ℂ (W ⊓ (G).invariantCore : Submodule ℂ (SmoothCore 2)) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨f, hf, g, -, h4, h5⟩ := split (W := W ⊓ (G).invariantCore) coreToL2_injective rot_symmetric (fun S hS k => equations_stable S hS k) equations_comm
    (heavy o i a b a' b') heavy_iff (fun c d _ _ w hw => ⟨h2 c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩) ⟨h3, hG⟩
  refine ⟨f, ⟨hf.2, hf.1.2⟩, g, h4, fun k hk => ⟨h5 k hk, ?_⟩⟩
  obtain ⟨H, hH, -, -, hHr⟩ := exists_hamiltonian M
  have h6 := h5 _ (heavy_map H hHr hk)
  rw [hH, map_smul, map_sum, inner_smul_left, sum_inner] at h6
  have h7 := (mul_eq_zero.mp h6).resolve_left (by simp)
  rw [← h7]
  exact Finset.sum_congr rfl fun α _ => ((M).charge_symmetric α ((M).charge α k) g).symm

/-- Charges preserve gauge invariance (upstream). -/
theorem charge_invariant (α : SpinIndex) {f : SmoothCore 2} (hf : f ∈ (G).invariantCore) : (M).charge α f ∈ (G).invariantCore :=
  of_subtype (FCP.BFSSSU2PhysicalDomainD3B.sourceOriginalCoreCharge_mem_invariantCore M G α) hf

#print axioms split
#print axioms rot_invariant
#print axioms heavy_map
#print axioms heavy_split
end Core
end
end FCP.HeavySplit
