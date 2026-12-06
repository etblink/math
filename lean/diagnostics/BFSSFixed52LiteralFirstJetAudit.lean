import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52LiteralFirstJet
import OAI.MathematicalPhysics.BFSS.Core

/-! Use the frozen assembly on the original paired boson and Fock carriers. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52

private theorem ne_zero_of_ray_derivative {E V : Type*}
    [SMul ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → V) (X : E) (d : V) (h : HasDerivAt (fun t : ℝ => f (t • X)) d 0)
    (hd : d ≠ 0) : f ≠ 0 := by
  intro hf
  have hz : (fun t : ℝ => f (t • X)) = fun _ : ℝ => (0 : V) := by
    funext t
    exact congrFun hf (t • X)
  rw [hz] at h
  exact hd (h.unique (hasDerivAt_const 0 (0 : V)))

theorem original_fock_trial_ne_zero_of_core_ray
    (s u : Boson 2 → ℝ) (core : Family → ℕ → Boson 2 → Fermion 2)
    (profile : ℚ × ℚ → Boson 2 → ℝ) (X : Boson 2)
    (hs : ∀ t : ℝ, s (t • X) = t ^ 2 * s X)
    (hu : ∀ t : ℝ, u (t • X) = t ^ 4 * u X)
    (hc : ∀ (f : Family) (p : ℕ) (t : ℝ),
      core f p (t • X) = t ^ (f.degree + p) • core f p X)
    (hp : ∀ w : Fin 2, ∃ d : ℝ, HasDerivAt (fun t : ℝ => profile (widths w) (t • X)) d 0)
    (hp0 : ∀ w : Fin 2, profile (widths w) ((0 : ℝ) • X) = 1)
    (hcore : core .S 1 X ≠ 0) :
    trial s u core profile ≠ 0 :=
  ne_zero_of_ray_derivative (trial s u core profile) X ((firstJetCoefficient : ℝ) • core .S 1 X)
    (trial_hasDerivAt_zero s u core profile X hs hu hc hp hp0)
    (smul_ne_zero (by norm_num [firstJetCoefficient]) hcore)

#print axioms original_fock_trial_ne_zero_of_core_ray
end
end FCP.BFSSFixed52Independent
