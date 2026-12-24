import ClassBound
import MultiplierSize

/-! LOCAL CANDIDATE, not qualified. Highest-weight vectors exist and generate; the linear bound for whole rotation types.

`W` is a finite-dimensional space of core functions stable under all rotations. `HasLevel W N`: every nonzero stable subspace of `W` contains a nonzero
vector that is killed by the raising operators of the plane `(o, i)`, is an eigenvector of `J_oi`, and has `(J_ab + J_a'b') v = N v`. If all constituents
of `W` have highest weight `λ`, this holds with `N = λ₂ + λ₃` (classical; the identification with `λ` is not formalised). Then the linear bound holds on
`W` when `N ≥ 3`. No group, Lie theorem or complete reducibility theorem is used: the top eigenspace of `J_oi` is killed by the raising operators. -/
set_option autoImplicit false

namespace FCP.TypeStates
noncomputable section
open FCP.WeightRestriction

section Abstract
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- `J_op` raises: `[J_op, J_oa + i J_pa] = J_oa + i J_pa`. -/
theorem raise_comm {J : ι → ι → Module.End ℂ V} (hJ : Rotations J) {o p a : ι} (hop : p ≠ o) (h1 : a ≠ o) (h2 : a ≠ p) (v : V) :
    J o p (J o a v + Complex.I • J p a v) = (J o a + Complex.I • J p a) (J o p v) + (J o a v + Complex.I • J p a v) := by
  have e1 := congrArg (fun T : Module.End ℂ V => T v) (hJ.comm o p o a)
  have e2 := congrArg (fun T : Module.End ℂ V => T v) (hJ.comm o p p a)
  simp only [hop, h1.symm, h2.symm, hop.symm, ite_true, ite_false, sub_zero, zero_sub, add_zero, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.neg_apply] at e1 e2
  rw [sub_eq_iff_eq_add] at e1 e2
  rw [map_add, map_smul, e1, e2, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [smul_add, smul_neg, neg_smul, neg_neg, smul_smul, Complex.I_mul_I, one_smul]
  abel

/-- Disjoint planes commute. -/
theorem plane_comm {J : ι → ι → Module.End ℂ V} (hJ : Rotations J) {o p a b : ι} (h1 : a ≠ o) (h2 : a ≠ p) (h3 : b ≠ o) (h4 : b ≠ p) (v : V) :
    J o p (J a b v) = J a b (J o p v) := by
  have e := congrArg (fun T : Module.End ℂ V => T v) (hJ.comm o p a b)
  simp only [h1.symm, h2.symm, h3.symm, h4.symm, ite_false, sub_zero, add_zero, smul_zero, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply] at e
  exact sub_eq_zero.mp e

/-- **Highest-weight vectors exist** in every nonzero finite-dimensional stable space. -/
theorem exists_highest {J : ι → ι → Module.End ℂ V} (hJ : Rotations J) {o p a b a' b' : ι} (hop : p ≠ o) (ha : a ≠ o ∧ a ≠ p) (hb : b ≠ o ∧ b ≠ p)
    (ha' : a' ≠ o ∧ a' ≠ p) (hb' : b' ≠ o ∧ b' ≠ p) (U : Submodule ℂ V) [FiniteDimensional ℂ U] (hU : Stable J (fun _ => True) U) (h0 : U ≠ ⊥) :
    ∃ v ∈ U, v ≠ 0 ∧ (∃ w : ℂ, J o p v = w • v) ∧ (∀ k, k ≠ o → k ≠ p → J o k v = (-Complex.I) • J p k v) ∧ ∃ N : ℂ, J a b v + J a' b' v = N • v := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr h0
  let H : Module.End ℂ U := (J o p).restrict (hU o p trivial trivial)
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image {μ : ℂ | H.HasEigenvalue μ} Complex.re (Module.End.finite_hasEigenvalue H) (Module.End.exists_eigenvalue H)
  -- raising the top eigenspace gives zero
  have hE : ∀ v ∈ U, J o p v = μ • v → ∀ k, k ≠ o → k ≠ p → J o k v = (-Complex.I) • J p k v := fun v hv he k h1 h2 => by
    by_contra hne
    let z : V := J o k v + Complex.I • J p k v
    have hzU : z ∈ U := U.add_mem (hU o k trivial trivial v hv) (U.smul_mem _ (hU p k trivial trivial v hv))
    have hz0 : z ≠ 0 := fun h => hne (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
    have hz : J o p z = (μ + 1) • z := by
      have h3 := raise_comm hJ hop h1 h2 v
      rw [he, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h3
      rw [add_smul, one_smul]; exact h3
    have h4 : H.HasEigenvalue (μ + 1) := Module.End.hasEigenvalue_of_hasEigenvector
      (x := ⟨z, hzU⟩) ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext hz), fun h => hz0 (congrArg Subtype.val h)⟩
    have h5 := hmax _ h4
    simp only [Complex.add_re, Complex.one_re] at h5
    linarith
  -- the other planes act on the top eigenspace
  let S : Submodule ℂ V := U ⊓ (J o p).eigenspace μ
  have hS : S ≠ ⊥ := fun h => by
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have h1 : (x : V) ∈ S := ⟨x.2, Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul)⟩
    rw [h] at h1
    exact hx.2 (Subtype.ext ((Submodule.mem_bot ℂ).mp h1))
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le inf_le_left
  have hT : ∀ v ∈ S, (J a b + J a' b') v ∈ S := fun v hv => by
    refine ⟨U.add_mem (hU a b trivial trivial v hv.1) (hU a' b' trivial trivial v hv.1), Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [LinearMap.add_apply, map_add, plane_comm hJ ha.1 ha.2 hb.1 hb.2, plane_comm hJ ha'.1 ha'.2 hb'.1 hb'.2, Module.End.mem_eigenspace_iff.mp hv.2,
      map_smul, map_smul, smul_add]
  obtain ⟨N, hN⟩ := Module.End.exists_eigenvalue ((J a b + J a' b').restrict hT)
  obtain ⟨x, hx⟩ := hN.exists_hasEigenvector
  have hxe := Module.End.mem_eigenspace_iff.mp x.2.2
  exact ⟨x, x.2.1, fun h => hx.2 (Subtype.ext h), ⟨μ, hxe⟩, hE x x.2.1 hxe, N, congrArg Subtype.val hx.apply_eq_smul⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq ι] in
/-- **A set that meets every nonzero stable subspace generates**, when the operators are symmetric for an inner product. -/
theorem generated_of_meets {J : ι → ι → Module.End ℂ V} (e : V →ₗ[ℂ] E) (he : Function.Injective e)
    (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hW : Stable J (fun _ => True) W) {X : Set V} (hX : X ⊆ W)
    (hm : ∀ U ≤ W, Stable J (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ∈ X ∧ v ≠ 0) : generated J (fun _ => True) X = W := by
  set G := generated J (fun _ => True) X with hG
  have hGW : G ≤ W := generated_le hX hW
  have hGs : Stable J (fun _ => True) G := generated_stable J _ X
  have : FiniteDimensional ℂ G := Submodule.finiteDimensional_of_le hGW
  refine le_antisymm hGW ?_
  let P : Submodule ℂ E := G.map e
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  let U : Submodule ℂ V := W ⊓ Pᗮ.comap e
  have hU : U = ⊥ := by
    by_contra h0
    obtain ⟨v, hv, hvX, hv0⟩ := hm U inf_le_left (fun a b _ _ w hw => ⟨hW a b trivial trivial w hw.1, fun y hy => by
      obtain ⟨g, hg, rfl⟩ := hy
      rw [← hs]; exact hw.2 _ ⟨_, hGs a b trivial trivial g hg, rfl⟩⟩) h0
    have h1 : inner ℂ (e v) (e v) = (0 : ℂ) := hv.2 _ ⟨v, mem_generated J _ X hvX, rfl⟩
    exact hv0 (he (by rw [inner_self_eq_zero.mp h1, map_zero]))
  intro w hw
  obtain ⟨g, hg, h1⟩ := (P.orthogonalProjectionOnto (e w)).2
  have h2 : w - g ∈ U := ⟨W.sub_mem hw (hGW hg), by
    change e (w - g) ∈ Pᗮ
    rw [map_sub, h1]; exact P.sub_starProjection_mem_orthogonal (e w)⟩
  rw [hU, Submodule.mem_bot, sub_eq_zero] at h2
  rw [h2]; exact hg
end Abstract

section Original
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.SliceTypeBound FCP.ValleyBound FCP.FrozenForm

/-- Every nonzero stable subspace of `W` contains a highest-weight vector with `J_ab + J_a'b' = N`. -/
def HasLevel (W : Submodule ℂ (SmoothCore 2)) (o i a b a' b' : Fin 9) (N : ℝ) : Prop :=
  ∀ U ≤ W, Stable (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧
    (∃ w : ℂ, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o i v = w • v) ∧
    (∀ k, k ≠ o → k ≠ i → rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o k v = (-Complex.I) • rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData i k v) ∧
    rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a b v + rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a' b' v = (N : ℂ) • v

theorem coreToL2_injective : Function.Injective (coreToL2 (N := 2)) := (injective_iff_map_eq_zero _).mpr fun f hf => by
  have h1 : (f : Boson 2 → Fermion 2) =ᵐ[volume] (fun _ => 0) := by
    refine (coreToL2_ae f).symm.trans ?_
    rw [hf]; exact Lp.coeFn_zero _ _ _
  exact DFunLike.ext _ _ fun x => congrFun ((f.continuous.ae_eq_iff_eq volume continuous_const).mp h1) x

theorem rot_symmetric (a b : Fin 9) (f g : SmoothCore 2) : inner ℂ (coreToL2 (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a b f)) (coreToL2 g) =
    inner ℂ (coreToL2 f) (coreToL2 (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a b g)) := by
  by_cases hab : a = b
  · have h1 := (FCP.FrameField.rot_rotations FCP.BFSSSU2GaugeG1A.pairedAlgebraData).anti a a
    have h2 : (2 : ℂ) • rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a a = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    rw [← hab, (smul_eq_zero.mp h2).resolve_left two_ne_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, inner_zero_left, inner_zero_right]
  · rw [rot_eq _ hab]; exact FCP.MultiplierSize.rotation_symmetric _ hab f g

/-- Highest-weight vectors exist in the original core, with a real weight. So `HasLevel` is about something that is always there. -/
theorem exists_highest_core {o i a b a' b' : Fin 9} (hio : i ≠ o) (ha : a ≠ o ∧ a ≠ i) (hb : b ≠ o ∧ b ≠ i) (ha' : a' ≠ o ∧ a' ≠ i) (hb' : b' ≠ o ∧ b' ≠ i)
    (U : Submodule ℂ (SmoothCore 2)) [FiniteDimensional ℂ U] (hU : Stable (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) U) (h0 : U ≠ ⊥) :
    ∃ v ∈ U, v ≠ 0 ∧ (∃ w : ℂ, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o i v = w • v) ∧
      (∀ k, k ≠ o → k ≠ i → rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o k v = (-Complex.I) • rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData i k v) ∧
      ∃ N : ℝ, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a b v + rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a' b' v = (N : ℂ) • v := by
  obtain ⟨v, hv, h1, h2, h3, N, hN⟩ := exists_highest (FCP.FrameField.rot_rotations FCP.BFSSSU2GaugeG1A.pairedAlgebraData) hio ha hb ha' hb' U hU h0
  refine ⟨v, hv, h1, h2, h3, N.re, ?_⟩
  have e : inner ℂ (coreToL2 (N • v)) (coreToL2 v) = inner ℂ (coreToL2 v) (coreToL2 (N • v)) := by
    rw [← hN, map_add, inner_add_left, inner_add_right, rot_symmetric, rot_symmetric]
  rw [map_smul, inner_smul_left, inner_smul_right] at e
  have h4 : inner ℂ (coreToL2 v) (coreToL2 v) ≠ (0 : ℂ) := fun h => h1 (coreToL2_injective (by rw [inner_self_eq_zero.mp h, map_zero]))
  rw [hN, Complex.conj_eq_iff_re.mp (mul_right_cancel₀ h4 e)]

/-- **The linear lower bound on a whole rotation type.** The constants do not depend on `W` or `N`. -/
theorem level_bound : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (o i a b a' b' : Fin 9) (N : ℝ) (W : Submodule ℂ (SmoothCore 2)), Axes o a b a' b' → i ≠ o → 3 ≤ N →
    FiniteDimensional ℂ W → Stable (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) W → HasLevel W o i a b a' b' N → ∀ f ∈ W,
      c * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f + C * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := FCP.ClassBound.class_bound
  refine ⟨c, C, hc, hC, fun o i a b a' b' N W hax hio hN hfin hW hL f hf => ?_⟩
  let X : Set (SmoothCore 2) := {v | v ∈ W ∧ (∃ w : ℂ, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o i v = w • v) ∧
    (∀ k, k ≠ o → k ≠ i → rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o k v = (-Complex.I) • rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData i k v) ∧
    rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a b v + rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a' b' v = (N : ℂ) • v}
  have hg : generated (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) X = W :=
    generated_of_meets coreToL2 coreToL2_injective rot_symmetric W hW (fun v hv => hv.1) fun U hUW hU h0 => by
      obtain ⟨v, hv, h1, h2, h3, h4⟩ := hL U hUW hU h0
      exact ⟨v, hv, ⟨hUW hv, h2, h3, h4⟩, h1⟩
  exact h X o i a b a' b' N hN ⟨hax, hio, fun v hv => hv.2.1, fun v hv => hv.2.2.1, by rw [hg]; exact hfin, fun v hv => hv.2.2.2⟩ f (by rw [hg]; exact hf)

#print axioms exists_highest_core
#print axioms level_bound
end Original
end
end FCP.TypeStates
