import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Finite-dimensional projection comparison for the BMN dimension-transfer
argument. The result is independent of the particular Hamiltonian. -/
set_option autoImplicit false
namespace FCP.BMNFiniteProjection
noncomputable section
open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem projection_sq_sum {ι : Type*} [Fintype ι]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ K) (x : E) :
    ‖K.starProjection x‖ ^ 2 = ∑ i, ‖inner ℂ (b i : E) x‖ ^ 2 := by
  change ‖K.orthogonalProjectionOnto x‖ ^ 2 = _
  rw [← b.sum_sq_norm_inner_right (K.orthogonalProjectionOnto x)]
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  change inner ℂ (b i : E) (K.starProjection x) = inner ℂ (b i : E) x
  rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr (b i).property]

theorem trace_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K U : Submodule ℂ E) [K.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ K) (d : OrthonormalBasis κ ℂ U) :
    (∑ i, ‖U.starProjection (b i : E)‖ ^ 2) =
      ∑ j, ‖K.starProjection (d j : E)‖ ^ 2 := by
  simp_rw [projection_sq_sum U d, projection_sq_sum K b]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [← inner_conj_symm (b i : E) (d j : E), RCLike.norm_conj]

theorem trace_complement {ι : Type*} [Fintype ι]
    (K U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ K) :
    (∑ i, ‖Uᗮ.starProjection (b i : E)‖ ^ 2) =
      (Fintype.card ι : ℝ) - ∑ i, ‖U.starProjection (b i : E)‖ ^ 2 := by
  have h (i : ι) : ‖Uᗮ.starProjection (b i : E)‖ ^ 2 =
      1 - ‖U.starProjection (b i : E)‖ ^ 2 := by
    have h := U.norm_sq_eq_add_norm_sq_starProjection (b i : E)
    have hb : ‖(b i : E)‖ = 1 := b.orthonormal.norm_eq_one i
    rw [hb] at h
    linarith
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem complement_trace_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K U : Submodule ℂ E) [K.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ K) (d : OrthonormalBasis κ ℂ U)
    (hcard : Fintype.card ι ≤ Fintype.card κ) :
    (∑ i, ‖Uᗮ.starProjection (b i : E)‖ ^ 2) ≤
      ∑ j, ‖Kᗮ.starProjection (d j : E)‖ ^ 2 := by
  rw [trace_complement K U b, trace_complement U K d, trace_swap K U b d]
  exact sub_le_sub_right (by exact_mod_cast hcard) _

theorem projection_perp_sq_bound {ι : Type*} [Fintype ι]
    (K U : Submodule ℂ E) [K.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ K) (x : E) (hx : x ∈ Uᗮ) :
    ‖K.starProjection x‖ ^ 2 ≤
      (∑ i, ‖Uᗮ.starProjection (b i : E)‖ ^ 2) * ‖x‖ ^ 2 := by
  rw [projection_sq_sum K b, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h : inner ℂ (b i : E) x = inner ℂ (Uᗮ.starProjection (b i : E)) x := by
    rw [Uᗮ.inner_starProjection_left_eq_right, Uᗮ.starProjection_eq_self_iff.mpr hx]
  rw [h]
  have hc := norm_inner_le_norm (𝕜 := ℂ) (Uᗮ.starProjection (b i : E)) x
  nlinarith only [hc, norm_nonneg (inner ℂ (Uᗮ.starProjection (b i : E)) x),
    norm_nonneg (Uᗮ.starProjection (b i : E)), norm_nonneg x,
    mul_self_le_mul_self (norm_nonneg _) hc]

theorem projection_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K U : Submodule ℂ E) [K.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ K) (d : OrthonormalBasis κ ℂ U)
    (hcard : Fintype.card ι ≤ Fintype.card κ)
    (η : ℝ) (hη : 0 ≤ η) (hclose : (∑ j, ‖Kᗮ.starProjection (d j : E)‖ ^ 2) ≤ η ^ 2)
    (w : E) :
    ‖K.starProjection w‖ ≤ ‖U.starProjection w‖ + η * ‖Uᗮ.starProjection w‖ := by
  have hA := complement_trace_le K U b d hcard
  have hB := projection_perp_sq_bound K U b (Uᗮ.starProjection w) (Uᗮ.starProjection_apply_mem w)
  have hC := mul_le_mul_of_nonneg_right (hA.trans hclose) (sq_nonneg ‖Uᗮ.starProjection w‖)
  have hD : ‖K.starProjection (Uᗮ.starProjection w)‖ ≤ η * ‖Uᗮ.starProjection w‖ := by
    have hE := hB.trans hC
    rw [← mul_pow] at hE
    exact le_of_sq_le_sq hE (mul_nonneg hη (norm_nonneg _))
  calc
    ‖K.starProjection w‖ = ‖K.starProjection (U.starProjection w) +
        K.starProjection (Uᗮ.starProjection w)‖ := by
        rw [← map_add, U.starProjection_add_starProjection_orthogonal]
    _ ≤ ‖K.starProjection (U.starProjection w)‖ +
        ‖K.starProjection (Uᗮ.starProjection w)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (K.norm_starProjection_apply_le _) hD

theorem finite_test {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K U : Submodule ℂ E) [K.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ K) (d : OrthonormalBasis κ ℂ U)
    (hcard : Fintype.card ι ≤ Fintype.card κ)
    (η : ℝ) (hη : 0 ≤ η) (hclose : (∑ j, ‖Kᗮ.starProjection (d j : E)‖ ^ 2) ≤ η ^ 2)
    (w : E) (hw : ‖w‖ = 1) (r : ℝ) (hr : ‖Kᗮ.starProjection w‖ ^ 2 ≤ r) :
    1 ≤ r + (‖U.starProjection w‖ + η * ‖Uᗮ.starProjection w‖) ^ 2 := by
  have h := projection_bound K U b d hcard η hη hclose w
  have hp := K.norm_sq_eq_add_norm_sq_starProjection w
  rw [hw] at hp
  have hs := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith only [hp, hr, hs]

/-- Close projection from a subspace into a finite-dimensional reference
space gives an injection, even if the source was not known finite-dimensional. -/
theorem kernel_projection_injective (K U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (c : ℝ) (hc : c < 1)
    (h : ∀ x : K, ‖Uᗮ.starProjection (x : E)‖ ≤ c * ‖(x : E)‖) :
    Function.Injective (U.orthogonalProjectionOnto.toLinearMap.comp K.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz : U.starProjection (x : E) = 0 := by
    have hzero := LinearMap.mem_ker.mp hx
    exact congrArg Subtype.val hzero
  have he : Uᗮ.starProjection (x : E) = (x : E) := by
    have ha := U.starProjection_add_starProjection_orthogonal (x : E)
    rw [hz, zero_add] at ha
    exact ha
  have hb := h x
  rw [he] at hb
  by_contra hn
  have hpos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr (fun h0 => hn (Subtype.ext h0))
  nlinarith only [hb, mul_pos (sub_pos.mpr hc) hpos]

theorem kernel_rank_le (K U : Submodule ℂ E) [U.HasOrthogonalProjection]
    [FiniteDimensional ℂ U] (c : ℝ) (hc : c < 1)
    (h : ∀ x : K, ‖Uᗮ.starProjection (x : E)‖ ≤ c * ‖(x : E)‖) :
    FiniteDimensional ℂ K ∧ Module.finrank ℂ K ≤ Module.finrank ℂ U := by
  let f := U.orthogonalProjectionOnto.toLinearMap.comp K.subtype
  have hf : Function.Injective f := kernel_projection_injective K U c hc h
  exact ⟨FiniteDimensional.of_injective f hf, LinearMap.finrank_le_finrank_of_injective hf⟩

/-- Graph approximation is enough: the reference vector need not be in the
operator domain. The residual bound is used only on the approximant. -/
theorem approximation_error (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (e z : E) (d : ℝ) (hz : ‖Kᗮ.starProjection z‖ ≤ d) :
    ‖Kᗮ.starProjection e‖ ≤ ‖e-z‖ + d := by
  have h := Kᗮ.norm_starProjection_apply_le (e-z)
  calc
    ‖Kᗮ.starProjection e‖ = ‖Kᗮ.starProjection (e-z) + Kᗮ.starProjection z‖ := by
      rw [← map_add, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h hz)

/-- The quarter-overlap constants exclude a kernel of rank at most two. -/
theorem rank_two_excluded (K U : Submodule ℂ E) [FiniteDimensional ℂ K]
    [K.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (d : OrthonormalBasis (Fin 2) ℂ U) (hcard : Module.finrank ℂ K ≤ 2)
    (hclose : ∀ j, ‖Kᗮ.starProjection (d j : E)‖ ≤ 1/8)
    (w : E) (hw : ‖w‖ = 1) (hρ : ‖U.starProjection w‖ ≤ 1/4)
    (hr : ‖Kᗮ.starProjection w‖ ^ 2 ≤ 3/4) : False := by
  let b := stdOrthonormalBasis ℂ K
  have hc : Fintype.card (Fin (Module.finrank ℂ K)) ≤ Fintype.card (Fin 2) := by
    simpa only [Fintype.card_fin] using hcard
  have hcl : (∑ j, ‖Kᗮ.starProjection (d j : E)‖ ^ 2) ≤ (3/16 : ℝ)^2 := by
    calc
      _ ≤ ∑ _j : Fin 2, (1/8 : ℝ)^2 := Finset.sum_le_sum fun j _ => by
        exact pow_le_pow_left₀ (norm_nonneg _) (hclose j) 2
      _ ≤ _ := by norm_num [Fin.sum_univ_two]
  have ht := finite_test K U b d hc (3/16) (by norm_num) hcl w hw (3/4) hr
  have hperp := Uᗮ.norm_starProjection_apply_le w
  rw [hw] at hperp
  have hsum : ‖U.starProjection w‖ + (3/16 : ℝ) * ‖Uᗮ.starProjection w‖ ≤ 7/16 := by
    linarith only [hρ, hperp]
  have hnon : 0 ≤ ‖U.starProjection w‖ + (3/16 : ℝ) * ‖Uᗮ.starProjection w‖ := by positivity
  have hsq := mul_self_le_mul_self hnon hsum
  nlinarith only [ht, hsq]

end
end FCP.BMNFiniteProjection

#print axioms FCP.BMNFiniteProjection.projection_sq_sum
#print axioms FCP.BMNFiniteProjection.trace_swap
#print axioms FCP.BMNFiniteProjection.trace_complement
#print axioms FCP.BMNFiniteProjection.complement_trace_le
#print axioms FCP.BMNFiniteProjection.projection_perp_sq_bound
#print axioms FCP.BMNFiniteProjection.projection_bound
#print axioms FCP.BMNFiniteProjection.finite_test

#print axioms FCP.BMNFiniteProjection.kernel_projection_injective
#print axioms FCP.BMNFiniteProjection.kernel_rank_le
#print axioms FCP.BMNFiniteProjection.approximation_error
#print axioms FCP.BMNFiniteProjection.rank_two_excluded
