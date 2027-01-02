import Plane78
import SourceBinding
namespace FCP.BMNFinite
noncomputable section
open NormedSpace
open OAI.BFSSQuantum
open scoped BigOperators

/-- Literal source coefficient of G18G, in (color,spin) order.
The source uses one half of gammaTwo. -/
def sourceCoeff78 (M : AlgebraData 2) (p q : Index) : ℝ :=
  if p.1 = q.1 then ((1/2 : ℝ) • M.gammaTwo 7 8) p.2 q.2 else 0

theorem gammaTwo78 (M : AlgebraData 2) : M.gammaTwo 7 8 = M.gamma 7 * M.gamma 8 := by
  have hc := M.gamma_clifford 7 8
  have hzero : M.gamma 7 * M.gamma 8 + M.gamma 8 * M.gamma 7 = 0 := by
    simpa using hc
  have hswap := eq_neg_of_add_eq_zero_right hzero
  unfold AlgebraData.gammaTwo
  rw [hswap]
  module

theorem sourceCoeff78_eq (M : AlgebraData 2) (hg : M.gamma = FCP.BFSSGamma9.gamma)
    (p q : Index) : sourceCoeff78 M p q = coeff78 p q := by
  unfold sourceCoeff78 coeff78 raw78
  rw [gammaTwo78 M, hg]
  simp only [Matrix.smul_apply, gamma_plane]
  by_cases hcolor : p.1 = q.1 <;> by_cases hspin : partner 7 8 p.2 = q.2 <;>
    simp [hcolor,hspin]; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem sourceSpin_exp78 (M : AlgebraData 2) (hg : M.gamma = FCP.BFSSGamma9.gamma)
    (t : ℝ) :
    sourceSpin M 7 8 t = exp (t • contraction (sourceCoeff78 M) (sourceMajorana M)) := by
  let : CompleteSpace (Fermion 2) := PiLp.completeSpace 2 (fun _ : Fin (2 ^ (8 * colorDim 2)) => ℂ)
  let : CompleteSpace Op := ContinuousLinearMap.instCompleteSpace
  rw [show sourceCoeff78 M = coeff78 from funext fun p => funext fun q => sourceCoeff78_eq M hg p q]
  change spinAction (sourceMajorana M) 7 8 t = _
  exact spin78_exp (B := Op) (sourceMajorana M) (source_sq M) (source_swap M) t

/-- Reindex the double sum on any original source labeling. -/
theorem source_contraction_transport {ι : Type*} [Fintype ι]
    (M : AlgebraData 2) (e : Index ≃ ι) (C : ι → ι → ℝ) (D : ι → Op)
    (hc : ∀ p q, C (e p) (e q) = sourceCoeff78 M p q)
    (hd : ∀ p, D (e p) = sourceMajorana M p) :
    contraction C D = contraction (sourceCoeff78 M) (sourceMajorana M) := by
  unfold contraction
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  rw [← e.sum_comp]
  simp_rw [hc,hd]

/-- Literal coefficient and Majorana transportation are the only outstanding
source-interface hypotheses; equality of conjugation is not used. -/
theorem sourceSpin_transport_exp {ι : Type*} [Fintype ι]
    (M : AlgebraData 2) (hg : M.gamma = FCP.BFSSGamma9.gamma)
    (e : Index ≃ ι) (C : ι → ι → ℝ) (D : ι → Op)
    (hc : ∀ p q, C (e p) (e q) = sourceCoeff78 M p q)
    (hd : ∀ p, D (e p) = sourceMajorana M p) (t : ℝ) :
    sourceSpin M 7 8 t = exp ((t : ℂ) • contraction C D) := by
  rw [source_contraction_transport M e C D hc hd, sourceSpin_exp78 M hg]
  rfl

/-- The already-proved full turn now applies to the literal exponential
of the source-normalized coefficient, on the negative CAR-volume sector. -/
theorem sourceExp78_anti (M : AlgebraData 2) (hg : M.gamma = FCP.BFSSGamma9.gamma)
    (v : Fermion 2) (hv : volume (sourceMajorana M) v = -v) (t : ℝ) :
    (exp ((t+2*Real.pi) • contraction (sourceCoeff78 M) (sourceMajorana M)) : Op) v =
      -((exp (t • contraction (sourceCoeff78 M) (sourceMajorana M)) : Op) v) := by
  rw [← sourceSpin_exp78 M hg, ← sourceSpin_exp78 M hg]
  exact sourceSpin_antiperiodic M 7 8 (by decide) v hv t

#print axioms gammaTwo78
#print axioms sourceCoeff78_eq
#print axioms sourceSpin_exp78
#print axioms source_contraction_transport
#print axioms sourceSpin_transport_exp
#print axioms sourceExp78_anti
end
end FCP.BMNFinite
