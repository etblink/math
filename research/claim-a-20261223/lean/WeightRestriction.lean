import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! LOCAL CANDIDATE, not qualified. An elementary substitute for branching from rotations of all axes to rotations fixing one axis `o`.

`J a b` are operators with the rotation relations. If every vector of a set `X` is annihilated by the raising operators
`J o a + i J p a` (`a ≠ o, p`) and is an eigenvector of `J o p`, then the operators that fix `o` already generate from `X` everything that
all rotations generate. `X` may contain highest-weight vectors of several copies of a type, or of several types.
Hence a linear map that intertwines only the rotations fixing `o`, into a space without the weight of `X`, kills the whole module.
Pure algebra: no groups, irreducibility, finite dimension or branching rule. No statement about the Hamiltonian. -/
set_option autoImplicit false

namespace FCP.WeightRestriction
variable {ι V L : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V] [AddCommGroup L] [Module ℂ L]

/-- `[J a b, J c d] = -i (δ_bc J a d - δ_ac J b d - δ_bd J a c + δ_ad J b c)`. -/
structure Rotations (J : ι → ι → Module.End ℂ V) : Prop where
  anti : ∀ a b, J b a = -J a b
  comm : ∀ a b c d, J a b * J c d - J c d * J a b = (-Complex.I) •
    ((if b = c then J a d else 0) - (if a = c then J b d else 0) - (if b = d then J a c else 0) + (if a = d then J b c else 0))

/-- `S` is mapped into itself by every rotation of axes satisfying `P`. -/
def Stable (J : ι → ι → Module.End ℂ V) (P : ι → Prop) (S : Submodule ℂ V) : Prop :=
  ∀ a b, P a → P b → ∀ w ∈ S, J a b w ∈ S

/-- The smallest subspace containing `X` and stable under the rotations of axes satisfying `P`. -/
def generated (J : ι → ι → Module.End ℂ V) (P : ι → Prop) (X : Set V) : Submodule ℂ V :=
  sInf {S | X ⊆ S ∧ Stable J P S}

omit [DecidableEq ι] in
theorem mem_generated (J : ι → ι → Module.End ℂ V) (P : ι → Prop) (X : Set V) : X ⊆ generated J P X :=
  fun _ hv => Submodule.mem_sInf.mpr fun _ h => h.1 hv

omit [DecidableEq ι] in
theorem generated_stable (J : ι → ι → Module.End ℂ V) (P : ι → Prop) (X : Set V) : Stable J P (generated J P X) :=
  fun a b ha hb _ hw => Submodule.mem_sInf.mpr fun S hS => hS.2 a b ha hb _ (Submodule.mem_sInf.mp hw S hS)

omit [DecidableEq ι] in
theorem generated_le {J : ι → ι → Module.End ℂ V} {P : ι → Prop} {X : Set V} {S : Submodule ℂ V} (hv : X ⊆ S) (hS : Stable J P S) :
    generated J P X ≤ S := sInf_le ⟨hv, hS⟩

/-- **The rotations fixing `o` generate the whole module from highest-weight vectors.** -/
theorem generated_eq {J : ι → ι → Module.End ℂ V} (hJ : Rotations J) {o p : ι} (hop : p ≠ o) {X : Set V} (hc : ∀ v ∈ X, ∃ r : ℂ, J o p v = r • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ p → J o a v = (-Complex.I) • J p a v) :
    generated J (fun _ => True) X = generated J (fun a => a ≠ o) X := by
  let W := generated J (fun a => a ≠ o) X
  have hW : Stable J (fun a => a ≠ o) W := generated_stable J _ X
  have hvW : X ⊆ W := mem_generated J _ X
  have hoo : J o o = 0 := by
    have h := hJ.anti o o
    have h2 : (2 : ℂ) • J o o = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  -- the part of `W` that the remaining rotations map into `W`
  let W' : Submodule ℂ V :=
    { carrier := {w | w ∈ W ∧ ∀ a, J o a w ∈ W}
      zero_mem' := ⟨W.zero_mem, fun a => by rw [map_zero]; exact W.zero_mem⟩
      add_mem' := fun h k => ⟨W.add_mem h.1 k.1, fun a => by rw [map_add]; exact W.add_mem (h.2 a) (k.2 a)⟩
      smul_mem' := fun r _ h => ⟨W.smul_mem r h.1, fun a => by rw [map_smul]; exact W.smul_mem r (h.2 a)⟩ }
  have hv' : X ⊆ W' := fun v hv => by
    refine ⟨hvW hv, fun a => ?_⟩
    by_cases h1 : a = o
    · rw [h1, hoo]; exact W.zero_mem
    by_cases h2 : a = p
    · obtain ⟨c, e⟩ := hc v hv
      rw [h2, e]; exact W.smul_mem c (hvW hv)
    · rw [hraise v hv a h1 h2]; exact W.smul_mem _ (hW p a hop h1 v (hvW hv))
  have hs' : Stable J (fun a => a ≠ o) W' := fun b d hb hd w hw => by
    refine ⟨hW b d hb hd w hw.1, fun a => ?_⟩
    have h := congrArg (fun T : Module.End ℂ V => T w) (hJ.comm o a b d)
    have e : J o a (J b d w) = J b d (J o a w) + (-Complex.I) • ((if a = b then J o d w else 0) - (if a = d then J o b w else 0)) := by
      rw [← sub_eq_iff_eq_add']
      refine h.trans ?_
      rw [ite_eq_right (Ne.symm hb), ite_eq_right (Ne.symm hd)]
      split_ifs <;> simp
    rw [e]
    refine W.add_mem (hW b d hb hd _ (hw.2 a)) (W.smul_mem _ (W.sub_mem ?_ ?_)) <;> split_ifs
    exacts [hw.2 d, W.zero_mem, hw.2 b, W.zero_mem]
  have hle : W ≤ W' := generated_le hv' hs'
  refine le_antisymm (generated_le hvW fun a b _ _ w hw => ?_)
    (generated_le (mem_generated J _ X) fun a b _ _ => generated_stable J _ X a b trivial trivial)
  by_cases ha : a = o
  · rw [ha]; exact (hle hw).2 b
  by_cases hb : b = o
  · rw [hb, hJ.anti o a]; exact W.neg_mem ((hle hw).2 a)
  · exact hW a b ha hb w hw

/-- **Restriction of weights.** `A` intertwines the rotations fixing `o`. `X` is as above, of weight `N` for `J a b + J c d`, planes
not containing `o`. If `N` is not an eigenvalue of `K a b + K c d` on `L`, then `A` vanishes on everything generated from `X`. -/
theorem intertwiner_eq_zero {J : ι → ι → Module.End ℂ V} (hJ : Rotations J) (K : ι → ι → Module.End ℂ L) {o p : ι} (hop : p ≠ o)
    {X : Set V} (hc : ∀ v ∈ X, ∃ r : ℂ, J o p v = r • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ p → J o a v = (-Complex.I) • J p a v)
    (A : V →ₗ[ℂ] L) (hA : ∀ a b, a ≠ o → b ≠ o → ∀ w, A (J a b w) = K a b (A w)) {a b c d : ι} (ha : a ≠ o) (hb : b ≠ o)
    (hc' : c ≠ o) (hd : d ≠ o) {N : ℂ} (hN : ∀ v ∈ X, J a b v + J c d v = N • v)
    (hL : ∀ y : L, K a b y + K c d y = N • y → y = 0) : ∀ w ∈ generated J (fun _ => True) X, A w = 0 := by
  have hv : ∀ v ∈ X, A v = 0 := fun v hv => hL _ (by rw [← hA a b ha hb, ← hA c d hc' hd, ← map_add, hN v hv, map_smul])
  rw [generated_eq hJ hop hc hraise]
  have hle : generated J (fun a => a ≠ o) X ≤ LinearMap.ker A :=
    generated_le (fun v h => LinearMap.mem_ker.mpr (hv v h)) fun a b ha hb w hw => by
      rw [LinearMap.mem_ker, hA a b ha hb, LinearMap.mem_ker.mp hw, map_zero]
  exact fun w hw => LinearMap.mem_ker.mp (hle hw)

#print axioms generated_eq
#print axioms intertwiner_eq_zero
end FCP.WeightRestriction
