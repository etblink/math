import HeavyPositivity

/-! LOCAL CANDIDATE, not qualified. The linear bound for sums of different rotation types.

Fix axes. `Good W`: `W` is a finite-dimensional rotation-stable space of core functions, and every nonzero stable subspace contains a nonzero highest-weight
vector with `(J_ab + J_a'b') v = N v` for some `N ≥ 3`, where `N` may depend on the subspace. The union of all good spaces is a linear space `heavy`, stable
under rotations. On it the bounds of CLA2 hold with constants that do not depend on anything: the linear bound, compactness, positivity.

Reason: `H + C - c⟨x⟩` commutes with the rotations. If it had a negative value on `W`, a negative eigenspace of its compression would be stable, so it would
contain a highest-weight vector violating `ClassBound.class_bound`. No orthogonality of types is used. Nothing about types with `λ₂ + λ₃ ≤ 2`. -/
set_option autoImplicit false

namespace FCP.MixedTypes
noncomputable section
open FCP.WeightRestriction

section Abstract
variable {ι V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Nonnegativity is detected on one vector of every stable subspace.** -/
theorem form_nonneg {J : ι → ι → Module.End ℂ V} (e : V →ₗ[ℂ] E) (he : Function.Injective e)
    (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hW : Stable J (fun _ => True) W) (B : Module.End ℂ V) (hB : ∀ f g, inner ℂ (e (B f)) (e g) = inner ℂ (e f) (e (B g)))
    (hBJ : ∀ a b f, B (J a b f) = J a b (B f))
    (hm : ∀ U ≤ W, Stable J (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ 0 ≤ (inner ℂ (e (B v)) (e v)).re) (f : V) (hf : f ∈ W) :
    0 ≤ (inner ℂ (e (B f)) (e f)).re := by
  let P : Submodule ℂ E := W.map e
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  let s : W ≃ₗ[ℂ] P := Submodule.equivMapOfInjective e he W
  have es : ∀ y : P, e (s.symm y : V) = y := fun y => by
    have h := congrArg Subtype.val (s.apply_symm_apply y)
    exact h
  let T : Module.End ℂ P := (P.orthogonalProjectionOnto : E →L[ℂ] P).toLinearMap.comp (e.comp (B.comp (W.subtype.comp s.symm.toLinearMap)))
  have hTi : ∀ y y' : P, inner ℂ (T y) y' = inner ℂ (e (B (s.symm y : V))) (y' : E) := fun y y' =>
    P.inner_orthogonalProjectionOnto_eq_of_mem_right y' _
  have hTi' : ∀ y y' : P, inner ℂ y (T y') = inner ℂ (y : E) (e (B (s.symm y' : V))) := fun y y' =>
    P.inner_orthogonalProjectionOnto_eq_of_mem_left y _
  have hTs : T.IsSymmetric := fun y y' => by
    rw [hTi, hTi']
    conv_lhs => rw [← es y']
    conv_rhs => rw [← es y]
    exact hB _ _
  let b := hTs.eigenvectorBasis rfl
  let μ := hTs.eigenvalues rfl
  have hb : ∀ i, T (b i) = (μ i : ℂ) • b i := hTs.apply_eigenvectorBasis rfl
  have hμ : ∀ i, 0 ≤ μ i := fun i => by
    -- the stable subspace of all `w` with `B w = μ w` weakly on `W`
    let U : Submodule ℂ V :=
      { carrier := {w | w ∈ W ∧ ∀ g ∈ W, inner ℂ (e g) (e (B w)) = (μ i : ℂ) * inner ℂ (e g) (e w)}
        zero_mem' := ⟨W.zero_mem, fun g _ => by simp⟩
        add_mem' := fun h k => ⟨W.add_mem h.1 k.1, fun g hg => by
          rw [map_add, map_add, map_add, inner_add_right, inner_add_right, h.2 g hg, k.2 g hg, mul_add]⟩
        smul_mem' := fun r w h => ⟨W.smul_mem r h.1, fun g hg => by
          rw [map_smul, map_smul, map_smul, inner_smul_right, inner_smul_right, h.2 g hg]; ring⟩ }
    have hUs : Stable J (fun _ => True) U := fun c d _ _ w hw => ⟨hW c d trivial trivial w hw.1, fun g hg => by
      rw [hBJ, ← hs, ← hs]; exact hw.2 _ (hW c d trivial trivial g hg)⟩
    have hbU : (s.symm (b i) : V) ∈ U := ⟨(s.symm (b i)).2, fun g hg => by
      have h := congrArg (fun y : P => inner ℂ (⟨e g, Submodule.mem_map_of_mem hg⟩ : P) y) (hb i)
      change inner ℂ (⟨e g, _⟩ : P) (T (b i)) = inner ℂ (⟨e g, _⟩ : P) ((μ i : ℂ) • b i) at h
      rw [hTi', inner_smul_right] at h
      rw [es]; exact h⟩
    have hU0 : U ≠ ⊥ := fun h => by
      rw [h, Submodule.mem_bot] at hbU
      have h1 : s.symm (b i) = 0 := Subtype.ext hbU
      exact b.orthonormal.ne_zero i (s.symm.map_eq_zero_iff.mp h1)
    obtain ⟨v, hv, hv0, h1⟩ := hm U (fun w hw => hw.1) hUs hU0
    have h2 := hv.2 v hv.1
    rw [hB, h2, inner_self_eq_norm_sq_to_K] at h1
    have h3 : ((μ i : ℂ) * ((‖e v‖ : ℝ) : ℂ) ^ 2).re = μ i * ‖e v‖ ^ 2 := by rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4 : 0 < ‖e v‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h => hv0 (he (by rw [h, map_zero]))) 2
    exact nonneg_of_mul_nonneg_left (h1.trans_eq h3) h4
  let y : P := s ⟨f, hf⟩
  have e1 : inner ℂ (T y) y = ∑ i, ((μ i * ‖inner ℂ (b i) y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.sum_inner_mul_inner (T y) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hTs y (b i), hb, inner_smul_right, mul_assoc, ← inner_conj_symm y (b i), Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    exact Complex.conj_mul' _
  have h5 : inner ℂ (T y) y = inner ℂ (e (B f)) (e f) := by
    rw [hTi]
    have h6 : s.symm y = ⟨f, hf⟩ := s.symm_apply_apply _
    rw [h6]; rfl
  rw [← h5, e1, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)

/-- **Good vectors in sums.** If every nonzero stable subspace of `W₁` and of `W₂` contains a vector satisfying `P`, so does every one of `W₁ ⊔ W₂`.
`P` is any property passed on by linear maps commuting with `J`, in the form needed here. -/
theorem meets_sup {J : ι → ι → Module.End ℂ V} (e : V →ₗ[ℂ] E) (he : Function.Injective e)
    (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) {W₁ W₂ : Submodule ℂ V} [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (h1 : Stable J (fun _ => True) W₁) (h2 : Stable J (fun _ => True) W₂) {κ : Type*} (R : κ → Submodule ℂ (Module.End ℂ V))
    (hR : ∀ S : Submodule ℂ V, Stable J (fun _ => True) S → ∀ k, ∀ A ∈ R k, ∀ v ∈ S, A v ∈ S)
    (m1 : ∀ U ≤ W₁, Stable J (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ ∃ k, ∀ A ∈ R k, A v = 0)
    (m2 : ∀ U ≤ W₂, Stable J (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ ∃ k, ∀ A ∈ R k, A v = 0)
    (U : Submodule ℂ V) (hU : U ≤ W₁ ⊔ W₂) (hUs : Stable J (fun _ => True) U) (h0 : U ≠ ⊥) : ∃ v ∈ U, v ≠ 0 ∧ ∃ k, ∀ A ∈ R k, A v = 0 := by
  by_cases h3 : U ⊓ W₁ = ⊥
  swap
  · obtain ⟨v, hv, r⟩ := m1 (U ⊓ W₁) inf_le_right (fun a b _ _ w hw => ⟨hUs a b trivial trivial w hw.1, h1 a b trivial trivial w hw.2⟩) h3
    exact ⟨v, hv.1, r⟩
  -- `S`: the part of `W₂` congruent to `U` modulo `W₁`, orthogonal to `W₁ ⊓ W₂`
  let P : Submodule ℂ E := (W₁ ⊓ W₂).map e
  have : FiniteDimensional ℂ (W₁ ⊓ W₂ : Submodule ℂ V) := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  let S : Submodule ℂ V := (W₂ ⊓ (U ⊔ W₁)) ⊓ Pᗮ.comap e
  have hSs : Stable J (fun _ => True) S := fun a b _ _ w hw => by
    refine ⟨⟨h2 a b trivial trivial w hw.1.1, ?_⟩, fun y hy => ?_⟩
    · obtain ⟨u, hu, x, hx, h⟩ := Submodule.mem_sup.mp hw.1.2
      rw [← h, map_add]
      exact Submodule.add_mem_sup (hUs a b trivial trivial u hu) (h1 a b trivial trivial x hx)
    · obtain ⟨g, hg, rfl⟩ := hy
      rw [← hs]; exact hw.2 _ ⟨_, ⟨h1 a b trivial trivial g hg.1, h2 a b trivial trivial g hg.2⟩, rfl⟩
  have hS0 : S ≠ ⊥ := fun h => h0 (by
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨x, hx, w, hw, hxw⟩ := Submodule.mem_sup.mp (hU hu)
    obtain ⟨g, hg, hge⟩ := (P.orthogonalProjectionOnto (e w)).2
    have h4 : w - g ∈ S := by
      refine ⟨⟨W₂.sub_mem hw hg.2, ?_⟩, ?_⟩
      · have : w - g = u + (-(x + g)) := by rw [← hxw]; abel
        rw [this]; exact Submodule.add_mem_sup hu (W₁.neg_mem (W₁.add_mem hx hg.1))
      · change e (w - g) ∈ Pᗮ
        rw [map_sub, hge]; exact P.sub_starProjection_mem_orthogonal (e w)
    rw [h, Submodule.mem_bot, sub_eq_zero] at h4
    have h5 : u ∈ U ⊓ W₁ := ⟨hu, by rw [← hxw, h4]; exact W₁.add_mem hx hg.1⟩
    rwa [h3, Submodule.mem_bot] at h5)
  obtain ⟨v, hv, hv0, k, hk⟩ := m2 S (fun w hw => hw.1.1) hSs hS0
  obtain ⟨u, hu, x, hx, huv⟩ := Submodule.mem_sup.mp hv.1.2
  refine ⟨u, hu, fun h => ?_, k, fun A hA => ?_⟩
  · -- otherwise `v ∈ W₁ ⊓ W₂`, orthogonal to itself
    have h6 : v ∈ W₁ := by rw [← huv, h, zero_add]; exact hx
    exact hv0 (he (by rw [inner_self_eq_zero.mp (hv.2 _ ⟨v, ⟨h6, hv.1.1⟩, rfl⟩ : inner ℂ (e v) (e v) = 0), map_zero]))
  · have h7 := hk A hA
    rw [← huv, map_add] at h7
    have h8 : A u ∈ U ⊓ W₁ := ⟨hR U hUs k A hA u hu, by
      rw [eq_neg_of_add_eq_zero_left h7]; exact W₁.neg_mem (hR W₁ h1 k A hA x hx)⟩
    rwa [h3, Submodule.mem_bot] at h8

/-- The form of `H + s - c Y`, for symmetric `H`, `Y` commuting with `J`. -/
theorem shifted_nonneg {J : ι → ι → Module.End ℂ V} (e : V →ₗ[ℂ] E) (he : Function.Injective e)
    (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hW : Stable J (fun _ => True) W) (H Y : Module.End ℂ V) (hH : ∀ f g, inner ℂ (e (H f)) (e g) = inner ℂ (e f) (e (H g)))
    (hY : ∀ f g, inner ℂ (e (Y f)) (e g) = inner ℂ (e f) (e (Y g))) (hHJ : ∀ a b f, H (J a b f) = J a b (H f)) (hYJ : ∀ a b f, Y (J a b f) = J a b (Y f))
    (s c : ℝ) (hm : ∀ U ≤ W, Stable J (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧
      c * (inner ℂ (e (Y v)) (e v)).re ≤ (inner ℂ (e (H v)) (e v)).re + s * ‖e v‖ ^ 2) (f : V) (hf : f ∈ W) :
    c * (inner ℂ (e (Y f)) (e f)).re ≤ (inner ℂ (e (H f)) (e f)).re + s * ‖e f‖ ^ 2 := by
  let B : Module.End ℂ V := H + (s : ℂ) • LinearMap.id - (c : ℂ) • Y
  have hBa : ∀ g, B g = H g + (s : ℂ) • g - (c : ℂ) • Y g := fun g => rfl
  have hBi : ∀ g, (inner ℂ (e (B g)) (e g)).re = (inner ℂ (e (H g)) (e g)).re + s * ‖e g‖ ^ 2 - c * (inner ℂ (e (Y g)) (e g)).re := fun g => by
    have h1 : (inner ℂ (e g) (e g)).re = ‖e g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (e g)
    rw [hBa, map_sub, map_add, map_smul, map_smul, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1]
  have hBs : ∀ f g, inner ℂ (e (B f)) (e g) = inner ℂ (e f) (e (B g)) := fun f g => by
    rw [hBa, hBa]
    simp only [map_sub, map_add, map_smul, inner_sub_left, inner_add_left, inner_smul_left, inner_sub_right, inner_add_right, inner_smul_right,
      Complex.conj_ofReal, hH f g, hY f g]
  have hBJ : ∀ a b f, B (J a b f) = J a b (B f) := fun a b f => by
    rw [hBa, hBa, map_sub, map_add, map_smul, map_smul, hHJ, hYJ]
  have key := form_nonneg e he hs W hW B hBs hBJ (fun U hUW hU h0 => by
    obtain ⟨v, hv, hv0, h⟩ := hm U hUW hU h0
    exact ⟨v, hv, hv0, by rw [hBi]; linarith⟩) f hf
  rw [hBi] at key; linarith

section Square
variable {κ : Type*} [Fintype κ]

/-- `(1/16) Σ Q_α²`. -/
def square (Q : κ → Module.End ℂ V) : Module.End ℂ V := (1 / 16 : ℂ) • ∑ α, (Q α).comp (Q α)

theorem square_apply (Q : κ → Module.End ℂ V) (f : V) : square Q f = (1 / 16 : ℂ) • ∑ α, Q α (Q α f) := by
  simp only [square, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]

theorem square_inner (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (hQ : ∀ α f g, inner ℂ (e (Q α f)) (e g) = inner ℂ (e f) (e (Q α g))) (f g : V) :
    inner ℂ (e (square Q f)) (e g) = (1 / 16 : ℂ) * ∑ α, inner ℂ (e (Q α f)) (e (Q α g)) := by
  have h : (starRingEnd ℂ) (1 / 16 : ℂ) = 1 / 16 := by
    rw [show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by push_cast; rfl]; exact Complex.conj_ofReal _
  rw [square_apply, map_smul, inner_smul_left, map_sum, sum_inner, h]
  exact congrArg _ (Finset.sum_congr rfl fun α _ => hQ α _ _)

theorem square_symmetric (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (hQ : ∀ α f g, inner ℂ (e (Q α f)) (e g) = inner ℂ (e f) (e (Q α g))) (f g : V) :
    inner ℂ (e (square Q f)) (e g) = inner ℂ (e f) (e (square Q g)) := by
  rw [square_inner e Q hQ, square_apply, map_smul, inner_smul_right, map_sum, inner_sum]
  exact congrArg _ (Finset.sum_congr rfl fun α _ => (hQ α _ _))

theorem square_form (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (hQ : ∀ α f g, inner ℂ (e (Q α f)) (e g) = inner ℂ (e f) (e (Q α g))) (f : V) :
    (inner ℂ (e (square Q f)) (e f)).re = 1 / 16 * ∑ α, ‖e (Q α f)‖ ^ 2 := by
  have h : ∀ α, inner ℂ (e (Q α f)) (e (Q α f)) = (((‖e (Q α f)‖ ^ 2 : ℝ)) : ℂ) := fun α => by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [square_inner e Q hQ, Finset.sum_congr rfl fun α _ => h α, ← Complex.ofReal_sum,
    show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- If `[T, Q_α] = (i/2) Σ G_αβ Q_β` with `G` antisymmetric, then `T` commutes with `Σ Q_α²`. -/
theorem square_comm (Q : κ → Module.End ℂ V) (T : Module.End ℂ V) (G : κ → κ → ℝ) (hG : ∀ α β, G β α = -G α β)
    (hT : ∀ α f, T (Q α f) = Q α (T f) + (Complex.I / 2) • ∑ β, ((G α β : ℝ) : ℂ) • Q β f) (f : V) : square Q (T f) = T (square Q f) := by
  have h : ∀ α, T (Q α (Q α f)) = Q α (Q α (T f)) + (Complex.I / 2) • ∑ β, ((G α β : ℝ) : ℂ) • (Q α (Q β f) + Q β (Q α f)) := fun α => by
    rw [hT, hT, map_add]
    simp only [map_smul, map_sum, smul_add, Finset.sum_add_distrib]
    rw [add_assoc]
  have hz : ∑ α, ∑ β, ((G α β : ℝ) : ℂ) • (Q α (Q β f) + Q β (Q α f)) = 0 := by
    have h1 : ∑ α, ∑ β, ((G α β : ℝ) : ℂ) • Q β (Q α f) = -∑ α, ∑ β, ((G α β : ℝ) : ℂ) • Q α (Q β f) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun β _ => by rw [hG α β, Complex.ofReal_neg, neg_smul]
    simp only [smul_add, Finset.sum_add_distrib, h1, add_neg_cancel]
  rw [square_apply, square_apply, map_smul, map_sum, Finset.sum_congr rfl fun α _ => h α, Finset.sum_add_distrib, ← Finset.smul_sum, hz, smul_zero, add_zero]

open FCP.RotationAlgebra OAI.BFSSQuantum in
/-- The same with the commutator in the form of `CoreRotation.rotation_charge_commutator`. -/
theorem square_comm_spinor (Q : SpinIndex → Module.End ℂ V) (T : Module.End ℂ V) (G : Matrix SpinIndex SpinIndex ℝ) (hG : ∀ α β, G β α = -G α β)
    (hT : ∀ α f, T (Q α f) = Q α (T f) + spinorCombination G (fun β => Q β f) α) (f : V) : square Q (T f) = T (square Q f) :=
  square_comm Q T (fun α β => G α β) hG hT f
end Square

#print axioms form_nonneg
#print axioms shifted_nonneg
#print axioms square_comm
#print axioms meets_sup
end Abstract
end
end FCP.MixedTypes
