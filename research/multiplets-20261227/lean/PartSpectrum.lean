import ChargeClosure
import EigenSplit
import SpectrumIff

/-! LOCAL CANDIDATE, not qualified. Abstract part: what `DiscretePart` says about the spectrum, as sets of complex numbers.

Let `H` be self-adjoint and nonnegative and let `K` satisfy `DiscretePart`. The part of `H` in `K` is self-adjoint and its spectrum is the set of the eigenvalues of `H` with an eigenvector in `K`. The part of `H` in the orthogonal complement of `K` is self-adjoint and its spectrum is `[0, ∞)`. `K` is the smallest closed space that contains the generators and is stable under the charges. -/
set_option autoImplicit false

namespace FCP.PartSpectrum
noncomputable section
open FCP.ClosedMultiplet FCP.ReducedSpectrum FCP.ChargeClosure FCP.EigenSplit
variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : κ → E →ₗ.[ℂ] E} {H : E →ₗ.[ℂ] E} {S : Set E} {K : Submodule ℂ E}

/-- The smallest closed subspace that contains `S` and is stable under the operators `A a`. -/
def Generated (A : κ → E →ₗ.[ℂ] E) (S : Set E) : Submodule ℂ E := sInf {W | IsClosed (W : Set E) ∧ S ⊆ W ∧ Stable A W}

/-- `P` is the orthogonal projection onto `W`. -/
structure IsProj (P : E →L[ℂ] E) (W : Submodule ℂ E) : Prop where
  fixed_iff : ∀ u, P u = u ↔ u ∈ W
  idem : ∀ u, P (P u) = P u
  symm : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v)

/-- The space of a discrete part is determined by its generators. -/
theorem generated_eq (h : DiscretePart A H S K) : Generated A S = K :=
  le_antisymm (sInf_le ⟨h.closed, h.contains, fun a u hu => (h.charges a).stable u hu⟩) (le_sInf fun W hW => h.minimal W hW.1 hW.2.1 hW.2.2)

/-- The eigenvalues of `H` with an eigenvector in `W`. -/
def Levels (H : E →ₗ.[ℂ] E) (W : Submodule ℂ E) : Set ℝ := {l | ∃ u ∈ W, u ≠ 0 ∧ u ∈ eigenspace H (l : ℂ)}

theorem levels_iff (H : E →ₗ.[ℂ] E) (W : Submodule ℂ E) (l : ℝ) : l ∈ Levels H W ↔ eigenspace H (l : ℂ) ⊓ W ≠ ⊥ :=
  ⟨fun ⟨u, h1, h2, h3⟩ h => h2 ((Submodule.mem_bot ℂ).mp (h ▸ (⟨h3, h1⟩ : u ∈ eigenspace H (l : ℂ) ⊓ W))), fun h => let ⟨u, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h; ⟨u, h1.2, h2, h1.1⟩⟩

theorem levels_mono (H : E →ₗ.[ℂ] E) {W W' : Submodule ℂ E} (h : W ≤ W') : Levels H W ⊆ Levels H W' := fun _ ⟨u, h1, h2⟩ => ⟨u, h h1, h2⟩

theorem levels_finite (h : DiscretePart A H S K) (L : ℝ) : {l ∈ Levels H K | l ≤ L}.Finite := (h.discrete L).subset fun l hl => ⟨hl.2, (levels_iff H K l).mp hl.1⟩
theorem levels_positive (h : DiscretePart A H S K) : ∃ ε > 0, ∀ l ∈ Levels H K, ε ≤ l := let ⟨ε, h1, h2⟩ := h.positive; ⟨ε, h1, fun l hl => h2 l ((levels_iff H K l).mp hl)⟩

section Complete
variable [CompleteSpace E]

/-- **The part in `K`.** -/
theorem inside (h : DiscretePart A H S K) (hH : IsSelfAdjoint H) : ∃ P : E →L[ℂ] E, IsProj P K ∧ ∃ hc : Commutes H P,
    (have : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe; IsSelfAdjoint (part H P hc)) ∧
    spectrumSet (part H P hc) = {z : ℂ | ∃ l ∈ Levels H K, z = (l : ℝ)} := by
  have hF : Eigen H (fun l : ℝ => eigenspace H (l : ℂ) ⊓ K) := fun l u hu => let ⟨h1, h2⟩ := mem_eigenspace.mp hu.1; ⟨⟨u, h1⟩, rfl, h2⟩
  have hK : Sp (fun l : ℝ => eigenspace H (l : ℂ) ⊓ K) = K := h.complete
  exact ⟨pr _, ⟨fun u => by rw [pr_iff, hK], pr_idem, pr_symm⟩, commutes hH hF, part_selfAdjoint hH pr_idem pr_symm _, (spectrum_eq hH hF h.discrete).trans (Set.ext fun z =>
    ⟨fun ⟨l, e, h4⟩ => ⟨l, (levels_iff H K l).mpr h4, e⟩, fun ⟨l, h4, e⟩ => ⟨l, e, (levels_iff H K l).mp h4⟩⟩)⟩

/-- The same with the properties of the set of eigenvalues. -/
theorem inside_all (h : DiscretePart A H S K) (hH : IsSelfAdjoint H) {W : Submodule ℂ E} (hW : W ≤ K) (hi : (Levels H W).Infinite) : ∃ P : E →L[ℂ] E, IsProj P K ∧ ∃ hc : Commutes H P,
    (have : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe; IsSelfAdjoint (part H P hc)) ∧
    spectrumSet (part H P hc) = {z : ℂ | ∃ l ∈ Levels H K, z = (l : ℝ)} ∧ (Levels H K).Infinite ∧ (∀ L, {l ∈ Levels H K | l ≤ L}.Finite) ∧ ∃ ε > 0, ∀ l ∈ Levels H K, ε ≤ l :=
  let ⟨P, h1, hc, h2, h3⟩ := inside h hH
  ⟨P, h1, hc, h2, h3, hi.mono (levels_mono H hW), levels_finite h, levels_positive h⟩

/-- **The part in the complement.** -/
theorem outside (h : DiscretePart A H S K) (hH : IsSelfAdjoint H) (hp : ∀ u : H.domain, 0 ≤ (inner ℂ (H u) (u : E)).re) : ∃ P : E →L[ℂ] E, IsProj P Kᗮ ∧ ∃ hc : Commutes H P,
    (have : CompleteSpace (fixed P) := (fixed_closed P).isComplete.completeSpace_coe; IsSelfAdjoint (part H P hc)) ∧
    spectrumSet (part H P hc) = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  have : CompleteSpace Kᗮ := (Submodule.isClosed_orthogonal K).completeSpace_coe
  let P : E →L[ℂ] E := Kᗮ.starProjection
  have hP : ∀ u, P u = u ↔ u ∈ Kᗮ := fun u => Submodule.starProjection_eq_self_iff
  have hi : ∀ u, P (P u) = P u := fun u => (hP _).mpr (Submodule.starProjection_apply_mem _ _)
  have hs : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v) := fun u v => Kᗮ.inner_starProjection_left_eq_right u v
  have key : ∀ x y : E, y ∈ K → x - y ∈ Kᗮ → x - y = P x := fun x y hy hxy =>
    (Submodule.eq_starProjection_of_mem_orthogonal hxy (by rw [sub_sub_cancel]; exact Submodule.le_orthogonal_orthogonal K hy)).symm
  have hc : Commutes H P := fun u => by
    obtain ⟨u', h1, h2, h3, h4⟩ := h.hamiltonian u
    exact ⟨u - u', key _ _ h1 h2, (H.map_sub u u').trans (key _ _ h3 h4)⟩
  refine ⟨P, ⟨hP, hi, hs⟩, hc, part_selfAdjoint hH hi hs hc, spectrum_part hH hi hs hc fun e => ⟨?_, fun he => ?_⟩⟩
  · rintro ⟨c, hc0, h1, -⟩
    by_contra he
    obtain ⟨u, h2, h3, h4⟩ := h.rest e (not_lt.mp he) c hc0
    have h5 := h1 u ((hP _).mpr h2)
    rw [h3, mul_one] at h5
    exact absurd h4 (not_lt.mpr h5)
  · obtain ⟨c, hc0, h1, h2⟩ := (FCP.SpectrumIff.regular_iff hH hp (fun e he δ hδ => let ⟨u, _, h3⟩ := h.rest e he δ hδ; ⟨u, h3⟩) e).mpr he
    refine ⟨c, hc0, fun u _ => h1 u, fun y hy => ?_⟩
    obtain ⟨u, hu⟩ := h2 y
    obtain ⟨v, h3, h4⟩ := hc u
    refine ⟨v, show P v = v by rw [h3, hi], ?_⟩
    rw [h3, h4, ← _root_.map_smul, ← _root_.map_sub, hu]; exact hy
end Complete

#print axioms generated_eq
#print axioms levels_iff
#print axioms levels_finite
#print axioms levels_positive
#print axioms inside
#print axioms inside_all
#print axioms outside
end
end FCP.PartSpectrum
