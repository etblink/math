import Mathlib
import BMNModeAverages
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNOdd
open Filter Topology
variable {ι V E F : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem orthogonal_summable (v : ι → E)
    (ho : ∀ i j, i ≠ j → (inner ℂ (v i) (v j)).re = 0)
    (hs : Summable fun i => ‖v i‖ ^ 2) : Summable v := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨s,hs'⟩ := summable_iff_vanishing_norm.mp hs (ε^2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h := (le_abs_self _).trans_lt (hs' t ht)
  rw [← norm_sum_sq_of_re_orth t v (fun i _ j _ hij => ho i j hij)] at h
  nlinarith only [h, hε, norm_nonneg (∑ i ∈ t, v i)]

theorem graph_parseval (D : V →ₗ[ℂ] E) (I : V →ₗ[ℂ] F) (P : ι → V →ₗ[ℂ] V)
    (idem : ∀ i f, P i (P i f) = P i f)
    (disj : ∀ i j, i ≠ j → ∀ f, P i (P j f) = 0)
    (symm : ∀ i f g,
      (inner ℂ (D (P i f)) (D g)).re = (inner ℂ (D f) (D (P i g))).re)
    (closable : ∀ y : E, (0,y) ∈ closure (Set.range (fun g : V => (I g, D g))) → y = 0)
    (f : V) (hin : HasSum (fun i => I (P i f)) (I f)) :
    HasSum (fun i => D (P i f)) (D f) ∧
      HasSum (fun i => ‖D (P i f)‖^2) (‖D f‖^2) := by
  have ho (i j : ι) (hne : i ≠ j) :
      (inner ℂ (D (P i f)) (D (P j f))).re = 0 := by
    rw [symm i f (P j f), disj i j hne, map_zero, inner_zero_right, Complex.zero_re]
  obtain ⟨y,hy⟩ := orthogonal_summable (fun i => D (P i f)) ho
    (form_summable_bound D P idem disj symm f).1
  have hi : Tendsto (fun s : Finset ι => I (f - ∑ i ∈ s, P i f)) (SummationFilter.unconditional ι).filter (𝓝 0) := by
    simpa only [map_sub, map_sum, sub_self] using (tendsto_const_nhds (x := I f)).sub hin
  have hd : Tendsto (fun s : Finset ι => D (f - ∑ i ∈ s, P i f)) (SummationFilter.unconditional ι).filter (𝓝 (D f - y)) := by
    simpa only [map_sub, map_sum] using (tendsto_const_nhds (x := D f)).sub hy
  have he := closable (D f - y) (mem_closure_of_tendsto (hi.prodMk_nhds hd)
    (Eventually.of_forall fun s => ⟨f - ∑ i ∈ s, P i f, rfl⟩))
  have hs : HasSum (fun i => D (P i f)) (D f) := (sub_eq_zero.mp he).symm ▸ hy
  exact ⟨hs, input_parseval_of_hasSum _ _ hs ho⟩
end FCP.BMNOdd
#print axioms FCP.BMNOdd.orthogonal_summable
#print axioms FCP.BMNOdd.graph_parseval

namespace FCP.BMNOdd
variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The input subspace need not be dense in the ambient output space.
In particular a parity-changing charge may take values outside it. -/
theorem restriction_closable (I D : V → E)
    (Z : V → E)
    (hs : ∀ f g, inner ℂ (D f) (D g) = inner ℂ (I f) (Z g))
    (y : E) (hy : (0,y) ∈ closure (Set.range fun f => (I f,D f))) : y = 0 := by
  have hz (g : V) : inner ℂ y (D g) = 0 := by
    have hc : IsClosed {p : E × E | inner ℂ p.2 (D g) = inner ℂ p.1 (Z g)} :=
      isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
    have hh : inner ℂ y (D g) = inner ℂ (0 : E) (Z g) :=
      closure_minimal (s := Set.range fun f => (I f,D f)) (by rintro _ ⟨f,rfl⟩; exact hs f g) hc hy
    simpa using hh
  have hclos : IsClosed {p : E × E | inner ℂ y p.2 = 0} :=
    isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have hzero : inner ℂ y y = 0 :=
    closure_minimal (s := Set.range fun f => (I f,D f)) (by rintro _ ⟨g,rfl⟩; exact hz g) hclos hy
  exact inner_self_eq_zero.mp hzero
end FCP.BMNOdd

#print axioms FCP.BMNOdd.restriction_closable
