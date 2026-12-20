import BFSSFixed52KineticExpand

/-! FIXED52 A bridge, part 2 (owner option B): pointwise pair expansion of a derivative
correction `Σ_d ⟪ψ, B_d ∂_d ψ⟫_ℝ` for any family of real-linear operators `B_d(x)`.

For differentiable row polynomials,

  `Σ_d ⟪ψ, B_d ∂_d ψ⟫_ℝ = Σ_{(l,r)} (Σ_d F_l ∂_d F_r · tR l r d + F_l F_r · betaR l r)`,

with `tR l r d = Σ c c' ⟪V_ρ, B_d V_ρ'⟫_ℝ` (derivative on the right profile) and
`betaR l r = Σ c c' Σ_d ⟪V_ρ, B_d ∂_d V_ρ'⟫_ℝ` (derivative on the right polynomial).
Pure algebra, independent of the audit conventions. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52CorrExpand

noncomputable section

open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52NativeProfileBinding
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

theorem sum_add_map' {ι : Type*} (L : List ι) (f g : ι → ℝ) :
    (L.map fun i => f i + g i).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)
variable (Bt : Boson → Index → Fermion2 →ₗ[ℝ] Fermion2)

/-- Correction coefficient with the derivative on the right profile. -/
def tR (l r : Sec) (x : Boson) (d : Index) : ℝ :=
  ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' => (ρ.coefficient : ℝ) * ρ'.coefficient *
    inner ℝ (V s u core ρ x) (Bt x d (V s u core ρ' x))).sum).sum

/-- Correction coefficient with the derivative on the right polynomial. -/
def betaR (l r : Sec) (x : Boson) : ℝ :=
  ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' => ∑ d : Index, (ρ.coefficient : ℝ) *
    ρ'.coefficient * inner ℝ (V s u core ρ x) (Bt x d (dV s u core ρ' x d))).sum).sum

theorem inner_corr {l r : Sec} {ρ ρ' : NRow} (hρ : ρ ∈ rowsAt l) (hρ' : ρ' ∈ rowsAt r) (x : Boson)
    (d : Index) :
    inner ℝ (((ρ.coefficient : ℝ) * Fr ρ x) • V s u core ρ x) (Bt x d (W s u core ρ' x (ed d))) =
      prof l x * dprof r x d * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (Bt x d (V s u core ρ' x))) +
        prof l x * prof r x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (Bt x d (dV s u core ρ' x d))) := by
  simp only [W, map_add, map_smul, DFr_of_mem hρ', Fr_of_mem hρ, Fr_of_mem hρ', inner_add_right,
    real_inner_smul_left, real_inner_smul_right, dprof, dV]
  ring

/-- **Correction expansion.** -/
theorem corr_expand (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ)) (x : Boson) :
    ∑ d : Index, inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Bt x d (fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d))) =
      (pairs.map fun lr => ∑ d : Index, prof lr.1 x * dprof lr.2 x d * tR s u core Bt lr.1 lr.2 x d +
        prof lr.1 x * prof lr.2 x * betaR s u core Bt lr.1 lr.2 x).sum := by
  set R := FCP.BFSSFixed52.rows
  have hψ : FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x =
      (R.map fun ρ => ((ρ.coefficient : ℝ) * Fr ρ x) • V s u core ρ x).sum := rfl
  have hd (d : Index) : inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
      (Bt x d (fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d))) =
      (R.map fun ρ => (R.map fun ρ' => inner ℝ (((ρ.coefficient : ℝ) * Fr ρ x) • V s u core ρ x)
        (Bt x d (W s u core ρ' x (ed d)))).sum).sum := by
    rw [trial_fderiv_apply s u core hdiff, map_list_sum, List.map_map, hψ, inner_sum_left]
    simp_rw [inner_sum_right]
    rfl
  simp_rw [hd]
  rw [← list_finset_comm]
  simp_rw [← list_finset_comm]
  rw [pair_group]
  refine congrArg List.sum (List.map_congr_left fun lr _ => ?_)
  have hrow : ∀ ρ ∈ rowsAt lr.1, ((rowsAt lr.2).map fun ρ' => ∑ d : Index,
      inner ℝ (((ρ.coefficient : ℝ) * Fr ρ x) • V s u core ρ x) (Bt x d (W s u core ρ' x (ed d)))).sum =
      ((rowsAt lr.2).map fun ρ' => ∑ d : Index,
        (prof lr.1 x * dprof lr.2 x d * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (Bt x d (V s u core ρ' x))) +
        prof lr.1 x * prof lr.2 x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (Bt x d (dV s u core ρ' x d))))).sum := fun ρ hρ =>
    congrArg List.sum (List.map_congr_left fun ρ' hρ' =>
      Finset.sum_congr rfl fun d _ => inner_corr s u core Bt hρ hρ' x d)
  rw [List.map_congr_left hrow]
  simp only [Finset.sum_add_distrib, sum_add_map', tR, betaR]
  congr 1
  · simp only [list_finset_comm, sum_mul_left]
  · simp only [← Finset.mul_sum, sum_mul_left]

end

#print axioms corr_expand

end FCP.BFSSFixed52CorrExpand
