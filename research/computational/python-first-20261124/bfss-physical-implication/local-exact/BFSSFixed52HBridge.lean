import BFSSFixed52KineticBridge

/-! FIXED52 H bridge (owner option B): the full H identity for the 52-row Gaussian trial,

  `∫ (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + ⟪ψ, Y ψ⟫_ℝ) = N · HLoc`,

for differentiable row polynomials and any real-linear pointwise `Y`, under the O5 identities of
the mass, `y`, `τ` and `ν` families with one common `N`. It combines `kinetic_bridge`,
`potential_bridge` and `HLoc_split`. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52HBridge

noncomputable section

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52GramInvariants FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)

/-- The potential integrand is integrable under O5 mass and O5 y. -/
theorem potential_integrable (Y : Boson → Fermion2 →ₗ[ℝ] Fermion2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, rowPair s u core l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY s u core Y l r x = N * famPoly yPair l r x) :
    Integrable (fun x => eval x.ofLp uP *
        ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 +
      inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Y x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x))) := by
  have hU := family_bridge uPair keysOK_u (fun l r x => eval x.ofLp uP * rowPair s u core l r x) N
    (fun l hl r hr x => by
      have hp : (l, r) ∈ pairs := by
        simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        exact ⟨l, hl, r, hr, rfl, rfl⟩
      simp only
      rw [hmass l hl r hr x, uPoly_eq hp]
      ring)
  have hYb := family_bridge yPair keysOK_y (rowPairY s u core Y) N hy
  have hptU (x : Boson) : eval x.ofLp uP *
      ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 =
        (pairs.map fun lr => prof lr.1 x * prof lr.2 x *
          (eval x.ofLp uP * rowPair s u core lr.1 lr.2 x)).sum := by
    rw [norm_sq_expand, ← sum_mul_left]
    refine congrArg List.sum (List.map_congr_left fun lr _ => ?_)
    ring
  simp_rw [hptU, pair_expand s u core Y]
  exact hU.1.add hYb.1

/-- **H bridge.** -/
theorem H_bridge (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ))
    (Y : Boson → Fermion2 →ₗ[ℝ] Fermion2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, rowPair s u core l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY s u core Y l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR s u core l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat s u core l r x j k + nuMat s u core l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    (∫ x, ((1 / 2 : ℝ) * ∑ d : Index,
        ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2 +
      eval x.ofLp uP * ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 +
      inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Y x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)))) =
      N * HLoc := by
  obtain ⟨hKi, hK⟩ := kinetic_bridge s u core hdiff N hmass htau hnu
  have hPi := potential_integrable s u core Y N hmass hy
  have hP := potential_bridge s u core Y N hmass hy
  simp_rw [add_assoc]
  rw [integral_add hKi hPi, hK, hP, HLoc_split]
  ring

end

#print axioms potential_integrable
#print axioms H_bridge

end FCP.BFSSFixed52HBridge
