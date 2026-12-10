import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Separate abstract convergent-series transport from the concrete operator algebra. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Exponential
noncomputable section

theorem exp_map_of_vanishing_powers {A V : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : A →L[ℂ] V) (T : A)
    (h : ∀ n : ℕ, L (T ^ (n + 1)) = 0) :
    L (NormedSpace.exp T) = L 1 := by
  let f : ℕ → A := fun n => ((n.factorial : ℂ)⁻¹) • T ^ n
  have hs : HasSum f (NormedSpace.exp T) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T
  have hm : HasSum (fun n => L (f n)) (L (NormedSpace.exp T)) :=
    L.hasSum hs
  have hz (n : ℕ) (hn : n ≠ 0) : L (f n) = 0 := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ k =>
      change L (((k.succ.factorial : ℂ)⁻¹) • T ^ (k + 1)) = 0
      rw [map_smul, h, smul_zero]
  have hzero : L (f 0) = L 1 := by
    change L (((Nat.factorial 0 : ℂ)⁻¹) • T ^ (0 : ℕ)) = L 1
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  calc
    L (NormedSpace.exp T) = ∑' n : ℕ, L (f n) := hm.tsum_eq.symm
    _ = L (f 0) := tsum_eq_single 0 hz
    _ = L 1 := hzero

#print axioms exp_map_of_vanishing_powers

end
end FCP.BFSSFixed52Exponential
