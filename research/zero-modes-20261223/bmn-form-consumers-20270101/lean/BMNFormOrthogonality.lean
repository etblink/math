import BMNRealGram
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Conditional form consumer. P acts on a linear core, which need not carry
a Hilbert norm. D need not preserve the components, be bounded, or be injective.
The required orthogonality is for the pulled-back form. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNOdd
open scoped BigOperators
open Filter Topology

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Polarization yields the real part of form invariance from invariance of
the diagonal under a linear core action. -/
theorem invariant_real_pairing (D : V →ₗ[ℂ] E) (U : V →ₗ[ℂ] V)
    (h : ∀ f, ‖D (U f)‖ ^ 2 = ‖D f‖ ^ 2) (f g : V) :
    (inner ℂ (D (U f)) (D (U g))).re = (inner ℂ (D f) (D g)).re := by
  have hfg := h (f + g)
  simp only [map_add, norm_add_sq (𝕜 := ℂ)] at hfg
  change ‖D (U f)‖ ^ 2 + 2 * (inner ℂ (D (U f)) (D (U g))).re +
    ‖D (U g)‖ ^ 2 = ‖D f‖ ^ 2 + 2 * (inner ℂ (D f) (D g)).re +
    ‖D g‖ ^ 2 at hfg
  linarith only [hfg, h f, h g]

/-- Projection symmetry for the real energy pairing is already sufficient
for finite Bessel's identity, including a possibly degenerate form. -/
theorem finite_form_split {ι : Type*} (D : V →ₗ[ℂ] E) (P : ι → V →ₗ[ℂ] V)
    (idem : ∀ i f, P i (P i f) = P i f)
    (disjoint : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0)
    (symm : ∀ i f g,
      (inner ℂ (D (P i f)) (D g)).re = (inner ℂ (D f) (D (P i g))).re)
    (s : Finset ι) (f : V) :
    ‖D f‖ ^ 2 = ‖D (f - ∑ i ∈ s, P i f)‖ ^ 2 + ∑ i ∈ s, ‖D (P i f)‖ ^ 2 := by
  classical
  have orth (i j : ι) (hij : i ≠ j) :
      (inner ℂ (D (P i f)) (D (P j f))).re = 0 := by
    rw [symm, disjoint i j hij, map_zero, inner_zero_right, Complex.zero_re]
  have self (i : ι) :
      (inner ℂ (D (P i f)) (D f)).re = ‖D (P i f)‖ ^ 2 := by
    calc
      _ = (inner ℂ (D (P i (P i f))) (D f)).re := by rw [idem]
      _ = (inner ℂ (D (P i f)) (D (P i f))).re := symm i (P i f) f
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hsum := norm_sum_sq_of_re_orth s (fun i => D (P i f))
    (fun i _ j _ hij => orth i j hij)
  have hp : (inner ℂ (D f) (∑ i ∈ s, D (P i f))).re =
      ∑ i ∈ s, ‖D (P i f)‖ ^ 2 := by
    rw [inner_sum]
    change Complex.reCLM (∑ i ∈ s, inner ℂ (D f) (D (P i f))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (inner ℂ (D f) (D (P i f))).re = _
    rw [show (inner ℂ (D f) (D (P i f))).re =
      (inner ℂ (D (P i f)) (D f)).re from inner_re_symm (𝕜 := ℂ) _ _]
    exact self i
  rw [map_sub, map_sum, norm_sub_sq (𝕜 := ℂ)]
  change ‖D f‖ ^ 2 = ‖D f‖ ^ 2 -
    2 * (inner ℂ (D f) (∑ i ∈ s, D (P i f))).re +
      ‖∑ i ∈ s, D (P i f)‖ ^ 2 + _
  rw [hp, hsum]
  ring

theorem finite_form_bound {ι : Type*} (D : V →ₗ[ℂ] E) (P : ι → V →ₗ[ℂ] V)
    (idem : ∀ i f, P i (P i f) = P i f)
    (disjoint : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0)
    (symm : ∀ i f g,
      (inner ℂ (D (P i f)) (D g)).re = (inner ℂ (D f) (D (P i g))).re)
    (s : Finset ι) (f : V) :
    ∑ i ∈ s, ‖D (P i f)‖ ^ 2 ≤ ‖D f‖ ^ 2 := by
  have he := finite_form_split D P idem disjoint symm s f
  linarith only [he, sq_nonneg ‖D (f - ∑ i ∈ s, P i f)‖]

/-- Output summability and the upper bound follow from finite form
orthogonality, with no output Fourier completeness assumption. -/
theorem form_summable_bound {ι : Type*} (D : V →ₗ[ℂ] E) (P : ι → V →ₗ[ℂ] V)
    (idem : ∀ i f, P i (P i f) = P i f)
    (disjoint : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0)
    (symm : ∀ i f g,
      (inner ℂ (D (P i f)) (D g)).re = (inner ℂ (D f) (D (P i g))).re)
    (f : V) :
    (Summable fun i => ‖D (P i f)‖ ^ 2) ∧
      (∑' i, ‖D (P i f)‖ ^ 2) ≤ ‖D f‖ ^ 2 := by
  exact ⟨summable_of_sum_le (fun i => sq_nonneg _) (fun s => finite_form_bound D P idem disjoint symm s f),
    Real.tsum_le_of_sum_le (fun i => sq_nonneg _) (fun s => finite_form_bound D P idem disjoint symm s f)⟩

end FCP.BMNOdd
#print axioms FCP.BMNOdd.invariant_real_pairing
#print axioms FCP.BMNOdd.finite_form_split
#print axioms FCP.BMNOdd.finite_form_bound
#print axioms FCP.BMNOdd.form_summable_bound
