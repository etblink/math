import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
import diagnostics.BFSSFixed52ExponentialSeries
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
  let L : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V v
  have hL (n : ℕ) : L (T ^ (n + 1)) = 0 := hpow n
  have hmap : L (NormedSpace.exp T) = L 1 :=
    exp_map_of_vanishing_powers L T hL
  change (NormedSpace.exp T) v = (1 : V →L[ℂ] V) v at hmap
  exact hmap.trans rfl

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
