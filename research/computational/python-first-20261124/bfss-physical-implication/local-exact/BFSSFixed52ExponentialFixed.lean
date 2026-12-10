import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Kernel annihilation implies exact all-angle fixedness on the original Fock action.
The series argument is carrier-generic before specializing the original representation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Exponential
noncomputable section
open OAI.BFSSQuantum FCP.BFSSP3AuxHardyG18G

theorem exp_apply_of_annihilation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (T : V →L[ℂ] V) (v : V)
    (h : T v = 0) : (NormedSpace.exp T) v = v := by
  have hpow (n : ℕ) : (T ^ (n + 1)) v = 0 := by
    rw [pow_succ]
    change (T ^ n) (T v) = 0
    rw [h, map_zero]
  have hs : HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • T ^ n) v)
      ((NormedSpace.exp T) v) :=
    (ContinuousLinearMap.apply ℂ V v).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)
  calc
    (NormedSpace.exp T) v = ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • T ^ n) v :=
      hs.tsum_eq.symm
    _ = (((Nat.factorial 0 : ℂ)⁻¹) • T ^ (0 : ℕ)) v := by
      apply tsum_eq_single 0
      intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ k =>
        change ((k.succ.factorial : ℂ)⁻¹) • (T ^ (k + 1)) v = 0
        rw [hpow, smul_zero]
    _ = v := by simp

#print axioms exp_apply_of_annihilation

private theorem euclidean_complete (n : ℕ) : CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
  PiLp.completeSpace 2 (fun _ : Fin n => ℂ)

theorem planeUnitary_fixed_of_annihilation (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (v : Fermion 2) (h : planeK M i v = 0) :
    (planeUnitary M i t : Op) v = v := by
  let : CompleteSpace (Fermion 2) := euclidean_complete (2 ^ (8 * colorDim 2))
  change (NormedSpace.exp ((t : ℂ) • planeK M i)) v = v
  apply exp_apply_of_annihilation
  change (t : ℂ) • planeK M i v = 0
  rw [h, smul_zero]

#print axioms planeUnitary_fixed_of_annihilation

end
end FCP.BFSSFixed52Exponential
