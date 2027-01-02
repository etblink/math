import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
namespace FCP.BMNGauge
noncomputable section
open scoped BigOperators
variable {I C V : Type*} [Fintype I] [Fintype C]

def spatialPull (R : Matrix I I ℝ) (x : I → C → ℝ) (i : I) (c : C) : ℝ :=
  ∑ j, R j i * x j c

def colorPull (A : Matrix C C ℝ) (x : I → C → ℝ) (i : I) (c : C) : ℝ :=
  ∑ d, A c d * x i d

theorem orbital_gauge_commute (R : Matrix I I ℝ) (A : Matrix C C ℝ) (x : I → C → ℝ) :
    spatialPull R (colorPull A x) = colorPull A (spatialPull R x) := by
  funext i c
  unfold spatialPull colorPull
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  ring

section Fixed
variable {X E : Type*}
def combinedAction (P : X → X) (U : E → E) (f : X → E) (x : X) : E :=
  U (f (P x))

theorem combined_commute (P Q : X → X) (U V : E → E)
    (hP : Function.Commute P Q) (hU : Function.Commute U V) (f : X → E) :
    combinedAction P U (combinedAction Q V f) =
      combinedAction Q V (combinedAction P U f) := by
  funext x
  unfold combinedAction
  rw [hP.eq, hU.eq]

theorem combined_preserves_fixed (P Q : X → X) (U V : E → E)
    (hP : Function.Commute P Q) (hU : Function.Commute U V) (f : X → E)
    (hf : combinedAction Q V f = f) :
    combinedAction Q V (combinedAction P U f) = combinedAction P U f := by
  rw [← combined_commute P Q U V hP hU, hf]
end Fixed

#print axioms orbital_gauge_commute
#print axioms combined_commute
#print axioms combined_preserves_fixed
end
end FCP.BMNGauge
