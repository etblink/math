import FrozenInequality

/-! LOCAL CANDIDATE, not qualified. The frozen energy bounds the rotation generators in two planes, at an abstract carrier:

`½ Σ_{m, k ≠ o} (‖p_km f‖² + ω² ‖z_km f‖²) + ½ ω Σ β_rs ⟨θ_r f, θ_s f⟩ ≥ ω (⟨f, (J_ab + J_cd) f⟩ - 2 ‖f‖²)`.

`k` runs over nine spatial directions, `m` over the two colours orthogonal to the frozen one. `J = L + S`, with `L` the orbital part
in the frozen slice and `S = ½ Σ (½(σ₁ + σ₂))_rs θ_r θ_s`. No statement about the Hamiltonian. -/
set_option autoImplicit false

namespace FCP.FrozenForm
open Finset FCP.FrozenInequality
variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : D →ₗ[ℂ] E}
  {R : Type*} [Fintype R] [DecidableEq R]

/-- Five distinct directions. -/
structure Axes (o a b c d : Fin 9) : Prop where
  nodup : [o, a, b, c, d].Nodup

/-- A sum over the directions other than `o`, split into two planes and four single directions. -/
theorem sum_axes {o a b c d : Fin 9} (h : Axes o a b c d) (F : Fin 9 → ℝ) :
    ∑ k ∈ univ.erase o, F k = (F a + F b) + (F c + F d) + ∑ k ∈ univ \ {o, a, b, c, d}, F k := by
  have hn := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨oa, ob, oc, od⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := hn
  have hs : univ.erase o = insert a (insert b (insert c (insert d (univ \ {o, a, b, c, d})))) := by
    ext k
    simp only [mem_erase, mem_univ, and_true, mem_insert, mem_sdiff, mem_singleton, true_and, not_or]
    constructor
    · intro hk; tauto
    · rintro (rfl | rfl | rfl | rfl | hk)
      exacts [Ne.symm oa, Ne.symm ob, Ne.symm oc, Ne.symm od, hk.1]
  rw [hs, sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]), sum_insert (by simp [cd]), sum_insert (by simp)]
  ring

theorem card_axes {o a b c d : Fin 9} (h : Axes o a b c d) : (univ \ {o, a, b, c, d} : Finset (Fin 9)).card = 4 := by
  have h1 : ({o, a, b, c, d} : Finset (Fin 9)).card = 5 := by
    have := List.toFinset_card_of_nodup h.nodup
    simpa using this
  rw [card_sdiff_of_subset (subset_univ _), h1]
  rfl

/-- One heavy colour: zero-point energy `4ω` and the orbital generators of two planes. -/
theorem colour_bound {p z : Fin 9 → D →ₗ[ℂ] D} (hp : ∀ k, Sym e (p k)) (hz : ∀ k, Sym e (z k)) (ω : ℝ) (f : D)
    (cc : ∀ k, p k (z k f) - z k (p k f) = (-Complex.I) • f) (cp : ∀ k l, p k (p l f) = p l (p k f))
    (cz : ∀ k l, z k (z l f) = z l (z k f)) {o a b c d : Fin 9} (h : Axes o a b c d) :
    8 * ω * ‖e f‖ ^ 2 + 2 * ω * (inner ℂ (e f) (e ((z a (p b f) - z b (p a f)) + (z c (p d f) - z d (p c f))))).re ≤
      ∑ k ∈ univ.erase o, (‖e (p k f)‖ ^ 2 + ω ^ 2 * ‖e (z k f)‖ ^ 2) := by
  rw [sum_axes h, map_add, inner_add_right, Complex.add_re]
  have b1 := plane_bound (hp a) (hp b) (hz a) (hz b) ω f (cc a) (cc b) (cp a b) (cz b a)
  have b2 := plane_bound (hp c) (hp d) (hz c) (hz d) ω f (cc c) (cc d) (cp c d) (cz d c)
  have b3 : ∑ _k ∈ univ \ {o, a, b, c, d}, ω * ‖e f‖ ^ 2 ≤
      ∑ k ∈ univ \ {o, a, b, c, d}, (‖e (p k f)‖ ^ 2 + ω ^ 2 * ‖e (z k f)‖ ^ 2) :=
    sum_le_sum fun k _ => coordinate_bound (hp k) (hz k) ω f (cc k)
  rw [sum_const, card_axes h, nsmul_eq_mul] at b3
  push_cast at b3
  linarith

/-- **The frozen form bound.** -/
theorem frozen_form_bound {p z : Fin 2 → Fin 9 → D →ₗ[ℂ] D} (hp : ∀ m k, Sym e (p m k)) (hz : ∀ m k, Sym e (z m k)) (ω : ℝ)
    (hω : 0 ≤ ω) (f : D) (cc : ∀ m k, p m k (z m k f) - z m k (p m k f) = (-Complex.I) • f)
    (cp : ∀ m k l, p m k (p m l f) = p m l (p m k f)) (cz : ∀ m k l, z m k (z m l f) = z m l (z m k f))
    {θ : R → D →ₗ[ℂ] D} (hs : ∀ r, Sym e (θ r)) (car : ∀ r s, θ r (θ s f) + θ s (θ r f) = if r = s then f else 0)
    {β l σ₁ σ₂ : Matrix R R ℂ} (H : OneBody β l σ₁ σ₂) (ht : (OneBody.P β l σ₁ σ₂).trace = ((20 : ℝ) : ℂ))
    {o a b c d : Fin 9} (h : Axes o a b c d) :
    ω * ((∑ m, (inner ℂ (e f) (e ((z m a (p m b f) - z m b (p m a f)) + (z m c (p m d f) - z m d (p m c f))))).re) +
        1 / 2 * (quad e θ f ((1 / 2 : ℂ) • (σ₁ + σ₂))).re - 2 * ‖e f‖ ^ 2) ≤
      1 / 2 * (∑ m, ∑ k ∈ univ.erase o, (‖e (p m k f)‖ ^ 2 + ω ^ 2 * ‖e (z m k f)‖ ^ 2)) + 1 / 2 * ω * (quad e θ f β).re := by
  have b1 := sum_le_sum fun m (_ : m ∈ (univ : Finset (Fin 2))) =>
    colour_bound (hp m) (hz m) ω f (cc m) (cp m) (cz m) h
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at b1
  have b2 := mul_le_mul_of_nonneg_left (fermion_bound hs f car H 20 ht) hω
  push_cast at b1
  linarith

#print axioms colour_bound
#print axioms frozen_form_bound
end FCP.FrozenForm
