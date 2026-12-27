import OddComponent
import ZeroModeInvariance

/-! LOCAL CANDIDATE, not qualified. Obligation D7 of `PROOF_OBLIGATION_ODD`, first part: a finite-dimensional space of core functions that is stable under the rotation generators is stable under the original rotations of space, spin and fermions. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.ModuleAction
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD11 FCP.ZeroModeInvariance
open scoped Matrix.Norms.Operator

/-- A family of linear maps with `d/dt U(t) f (x) = U(t) (D f) (x)` keeps every finite-dimensional space that `D` keeps. Coefficients are the entries of a matrix exponential, the same at every point. -/
theorem keeps {X F V : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F] (ev : X → V →ₗ[ℂ] F) (sep : ∀ f g : V, (∀ x, ev x f = ev x g) → f = g) (U : ℝ → V →ₗ[ℂ] V) (D : V →ₗ[ℂ] V)
    (h0 : ∀ f, U 0 f = f) (hd : ∀ f x t, HasDerivAt (fun s => ev x (U s f)) (ev x (U t (D f))) t) (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hW : ∀ f ∈ W, D f ∈ W) (t : ℝ) {f : V} (hf : f ∈ W) : U t f ∈ W := by
  let b := Module.finBasis ℂ W
  let n := Module.finrank ℂ W
  let A : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b (D.restrict hW)
  have hA : ∀ k, D (b k : V) = ∑ l, A l k • (b l : V) := fun k => by
    have h1 := b.sum_repr (D.restrict hW (b k))
    have h2 := congrArg (Subtype.val) h1
    rw [show ((D.restrict hW (b k) : W) : V) = D (b k : V) from rfl] at h2
    rw [← h2, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun l _ => congrArg (· • (b l : V)) (LinearMap.toMatrix_apply b b (D.restrict hW) l k).symm
  have key : ∀ k, U t (b k : V) = ∑ l, (NormedSpace.exp ((t : ℂ) • A)) l k • (b l : V) := fun k => by
    refine sep _ _ fun x => ?_
    -- `Σ_l exp((t - s) A)_{lk} U(s) b_l` does not depend on `s`
    have hE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (((t - s : ℝ) : ℂ) • A)) (-(A * NormedSpace.exp (((t - s : ℝ) : ℂ) • A))) s := fun s => by
      have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (((t - s : ℝ) : ℂ))
      have h2 : HasDerivAt (fun s : ℝ => ((t - s : ℝ) : ℂ)) (-1) s := by
        have := ((hasDerivAt_id s).const_sub t).ofReal_comp; simpa using this
      have h3 := h1.scomp s h2
      rw [neg_one_smul] at h3; exact h3
    have hc : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∑ l, (NormedSpace.exp (((t - s : ℝ) : ℂ) • A)) l k • ev x (U s (b l : V))) 0 s := fun s => by
      have h1 : ∀ l, HasDerivAt (fun s : ℝ => (NormedSpace.exp (((t - s : ℝ) : ℂ) • A)) l k) ((-(A * NormedSpace.exp (((t - s : ℝ) : ℂ) • A))) l k) s := fun l =>
        hasDerivAt_pi.mp (hasDerivAt_pi.mp (hE s) l) k
      have h2 := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => (h1 l).smul (hd (b l : V) x s)
      refine h2.congr_deriv ?_
      simp only [hA, map_sum, map_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Matrix.neg_apply, Matrix.mul_apply, neg_smul, Finset.sum_smul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm, add_eq_zero_iff_eq_neg, neg_neg]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    have h3 := is_const_of_deriv_eq_zero (fun s => (hc s).differentiableAt) (fun s => (hc s).deriv) t 0
    simp only [sub_self, sub_zero, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h0] at h3
    rw [h3, map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).symm
  have h1 := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
  rw [Submodule.coe_sum] at h1
  have h2 : f = ∑ k, b.repr ⟨f, hf⟩ k • (b k : V) := h1.symm
  rw [h2, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul, key]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (b l).2)
#print axioms keeps
end
end FCP.ModuleAction
