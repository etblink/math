import PhysicalSpin
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2RealGammaProbe
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum
open scoped Matrix

theorem gamma_row (i : Fin 9) (p q : Fin 16) :
    FCP.BFSSGamma9.gamma i p q =
      if rowPerm i p = q then (rowSign i p : ℝ) else 0 := by
  change ((if rowPerm i p = q then rowSign i p else 0 : ℤ) : ℝ) = _
  split <;> simp_all

theorem gamma_plane (i j : Fin 9) (p q : Fin 16) :
    (FCP.BFSSGamma9.gamma i * FCP.BFSSGamma9.gamma j) p q =
      if partner i j p = q then (coeff i j p : ℝ) else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [gamma_row]
  rw [Finset.sum_eq_single (rowPerm i p)]
  · simp [partner, coeff, rowPerm, rowSign]
    split <;> simp_all
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

abbrev Op := Fermion 2 →L[ℂ] Fermion 2
def theta (M : AlgebraData 2) (p : Index) : Op := M.theta p.2 p.1

theorem theta_car (M : AlgebraData 2) (p q : Index) :
    theta M p * theta M q + theta M q * theta M p = if p = q then 1 else 0 := by
  have h := M.theta_CAR p.2 q.2 p.1 q.1
  change theta M p * theta M q + theta M q * theta M p = _ at h
  by_cases hpq : p = q
  · subst q
    simpa using h
  · have hne : ¬(p.2 = q.2 ∧ p.1 = q.1) := by
      rintro ⟨h₂,h₁⟩
      exact hpq (Prod.ext h₁ h₂)
    simpa [hne,hpq] using h

def sourceMajorana (M : AlgebraData 2) : Index → Op := normal (theta M)

theorem source_sq (M : AlgebraData 2) (p : Index) :
    sourceMajorana M p * sourceMajorana M p = 1 :=
  normal_sq (theta M) (theta_car M) p

theorem source_swap (M : AlgebraData 2) (p q : Index) (h : p ≠ q) :
    sourceMajorana M p * sourceMajorana M q =
      -(sourceMajorana M q * sourceMajorana M p) :=
  normal_swap (theta M) (theta_car M) h

theorem source_star (M : AlgebraData 2) (p : Index) :
    star (sourceMajorana M p) = sourceMajorana M p := by
  simp [sourceMajorana, normal, theta, star_smul, (M.theta_selfAdjoint p.2 p.1).star_eq]

def sourceSpin (M : AlgebraData 2) (i j : Fin 9) (t : ℝ) : Op :=
  spinAction (sourceMajorana M) i j t

theorem sourceSpin_add (M : AlgebraData 2) (i j : Fin 9) (h : i < j) (s t : ℝ) :
    sourceSpin M i j (s+t) = sourceSpin M i j s * sourceSpin M i j t :=
  spin_add _ (source_sq M) (source_swap M) i j h s t

theorem sourceSpin_full (M : AlgebraData 2) (i j : Fin 9) (h : i < j) :
    sourceSpin M i j (2*Real.pi) = volume (sourceMajorana M) :=
  spin_full _ (source_swap M) i j h

theorem sourceSpin_periodic (M : AlgebraData 2) (i j : Fin 9) (h : i < j) (t : ℝ) :
    sourceSpin M i j (t+4*Real.pi) = sourceSpin M i j t :=
  spin_periodic _ (source_sq M) (source_swap M) i j h t

theorem sourceSpin_unitary (M : AlgebraData 2) (i j : Fin 9) (h : i < j) (t : ℝ) :
    sourceSpin M i j t * star (sourceSpin M i j t) = 1 ∧
    star (sourceSpin M i j t) * sourceSpin M i j t = 1 :=
  spin_unitary _ (source_sq M) (source_swap M) (source_star M) i j h t

/-- Half-period on the negative eigenspace of the CAR volume. -/
theorem sourceSpin_antiperiodic (M : AlgebraData 2) (i j : Fin 9) (h : i < j)
    (v : Fermion 2) (hv : volume (sourceMajorana M) v = -v) (t : ℝ) :
    sourceSpin M i j (t+2*Real.pi) v = -(sourceSpin M i j t v) := by
  rw [sourceSpin_add M i j h]
  change sourceSpin M i j t (sourceSpin M i j (2*Real.pi) v) = _
  rw [sourceSpin_full M i j h, hv, map_neg]

#print axioms gamma_row
#print axioms gamma_plane
#print axioms theta_car
#print axioms source_sq
#print axioms source_swap
#print axioms source_star
#print axioms sourceSpin_add
#print axioms sourceSpin_full
#print axioms sourceSpin_periodic
#print axioms sourceSpin_unitary
#print axioms sourceSpin_antiperiodic
end
end FCP.BMNFinite
