import VectorFamily
import Transport
import HeavyNonzero
import FullSpectrum

/-! LOCAL CANDIDATE, not qualified. Witness for `OddSpace.oddPhysical`, second part: the functions.

`cross k x` is the colour cross product of the row `x_k` with every row of `x`. The candidate is `v_k(x) = φ(‖x‖) Y(cross k x) s`, with `Y` the original massless fermion field, `s` the invariant fermion vector and `φ` a radial bump function. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.OddFamily
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.WeakRotation FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52 Polynomial

local notation "M" => pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-! ### The cross product. -/
section Cross

/-- Cross product of the row `x_k` with the rows of `x`. -/
def cross (k : Fin 9) (x : B) : B := WithLp.toLp 2 fun p =>
  x (k, p.2 + 1) * x (p.1, p.2 + 2) - x (k, p.2 + 2) * x (p.1, p.2 + 1)

theorem cross_apply (k : Fin 9) (x : B) (j : Fin 9) (c : Fin 3) : cross k x (j, c) = x (k, c + 1) * x (j, c + 2) - x (k, c + 2) * x (j, c + 1) := rfl

/-- Colour rotations. -/
theorem cross_colour {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1) (hd : R.det = 1) {x y : B} (h : ∀ i a, y (i, a) = ∑ b, R a b * x (i, b)) (k j : Fin 9) (c : Fin 3) :
    cross k y (j, c) = ∑ b, R c b * cross k x (j, b) := by
  have h1 := FCP.ValleyVector.cofactors hR hd
  rw [Matrix.adjugate_fin_three] at h1
  have e := fun i j => congrFun (congrFun h1 i) j
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp [Matrix.transpose_apply] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  simp only [cross_apply, h, Fin.sum_univ_three]
  fin_cases c
  · simp; rw [← e00, ← e10, ← e20]; ring
  · simp; rw [← e01, ← e11, ← e21]; ring
  · simp; rw [← e02, ← e12, ← e22]; ring

/-- Spatial rotations. -/
theorem cross_space {S : Matrix (Fin 9) (Fin 9) ℝ} {x y : B} (h : ∀ i a, y (i, a) = ∑ l, S l i * x (l, a)) (k j : Fin 9) (c : Fin 3) :
    cross k y (j, c) = ∑ l, S l k * ∑ m, S m j * cross l x (m, c) := by
  rw [cross_apply, h, h, h, h, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [cross_apply]; ring

theorem orth_of {R : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ C D, ∑ E, R C E * R D E = if C = D then 1 else 0) : R * R.transpose = 1 := by
  ext C D; rw [Matrix.mul_apply, Matrix.one_apply]; exact h C D

theorem cross_smooth (k : Fin 9) (p : Fin 9 × Fin 3) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : B => cross k x p := by
  change ContDiff ℝ _ fun x : B => x (k, p.2 + 1) * x (p.1, p.2 + 2) - x (k, p.2 + 2) * x (p.1, p.2 + 1)
  fun_prop
end Cross

#print axioms cross_colour
#print axioms cross_space

/-! ### Core functions with a radial cut-off. -/
section Cut
variable {N : ℕ}

/-- `φ ψ`. -/
def cut (ψ : Boson N → Fermion N) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) : SmoothCore N where
  toFun := fun x => (radialCutoff N 1 x : ℂ) • ψ x
  contDiff' := (Complex.ofRealCLM.contDiff.comp (radialCutoff_smooth 1)).smul hψ
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Boson N) (Real.sqrt (2 / 1))) fun x hx => ?_
    have h : radialCutoff N 1 x = 0 := by
      by_contra h0
      exact hx (mem_closedBall_zero_iff.mpr (radialCutoff_radius one_pos x h0))
    change (radialCutoff N 1 x : ℂ) • ψ x = 0
    rw [h, Complex.ofReal_zero, zero_smul]
  tsupport_subset' := by intro x hx; trivial

theorem cut_apply (ψ : Boson N → Fermion N) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (x : Boson N) : cut ψ hψ x = (radialCutoff N 1 x : ℂ) • ψ x := rfl

theorem cutoff_isometry (R : Boson N ≃ₗᵢ[ℝ] Boson N) (x : Boson N) : radialCutoff N 1 (R x) = radialCutoff N 1 x := by
  unfold radialCutoff; rw [LinearIsometryEquiv.norm_map]
end Cut

/-! ### The field applied to the invariant vector. -/

/-- `Y(y) s`. -/
def L (y : Boson 2) : Fermion 2 := FieldPowers.Y y s₀

theorem L_Z (y : Boson 2) : L y = FieldPowers.Z X y := by unfold L FieldPowers.Z; rw [aeval_X]

theorem coreY_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Fin 3 → Fin 9 → E →L[ℂ] E) (w : E) (y : Fin 9 → Fin 3 → ℝ) :
    coreY (fun a i => (K a i).restrictScalars ℝ) y w = ∑ p : Fin 9 × Fin 3, y p.1 p.2 • (1 / Real.sqrt 2 : ℝ) • K p.2 p.1 w := by
  rw [Fintype.sum_prod_type_right]
  unfold coreY coreZ
  simp only [_root_.smul_apply, _root_.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun j _ => smul_comm (1 / Real.sqrt 2 : ℝ) (y j C) (K C j w)

theorem exists_coeff : ∃ κ : Fin 9 × Fin 3 → Fermion 2, ∀ y : Boson 2, L y = ∑ p : Fin 9 × Fin 3, y p • κ p :=
  ⟨fun p => (1 / Real.sqrt 2 : ℝ) • originalTrialK M p.2 p.1 s₀, fun y => (FieldPowers.field_eq y s₀).trans (coreY_coeff (originalTrialK M) s₀ (trialCoordinates y))⟩

theorem L_smul (r : ℝ) (y : Boson 2) : L (r • y) = r • L y := by
  obtain ⟨κ, h⟩ := exists_coeff
  rw [h, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => mul_smul r (y p) (κ p)

theorem L_sum (r : Fin 9 → ℝ) (y : Fin 9 → Boson 2) (z : Boson 2) (hz : ∀ p, z p = ∑ l, r l * y l p) : L z = ∑ l, r l • L (y l) := by
  obtain ⟨κ, h⟩ := exists_coeff
  simp only [h, hz, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem L_cross_smooth (k : Fin 9) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Boson 2 => L (cross k x) := by
  obtain ⟨κ, h⟩ := exists_coeff
  simp only [h]
  exact ContDiff.sum fun p _ => (cross_smooth k p).smul contDiff_const

#print axioms L_cross_smooth

/-- **The candidate family.** -/
def v (k : Fin 9) : SmoothCore 2 := cut (fun x => L (cross k x)) (L_cross_smooth k)

theorem v_apply (k : Fin 9) (x : Boson 2) : v k x = (radialCutoff 2 1 x : ℂ) • L (cross k x) := rfl

/-- **Gauge invariance.** -/
theorem v_invariant (k : Fin 9) : v k ∈ (G).invariantCore := FCP.Approximation.mem_invariantCore _ fun g x => by
  have h1 : cross k ((G).boson g x) = (G).boson g (cross k x) := by
    ext ⟨j, c⟩
    have h2 := FCP.BFSSFixed52ActualCoreBinding.actualColor_coordinates g x
    have h3 := FCP.BFSSFixed52ActualCoreBinding.actualColor_coordinates g (cross k x)
    refine (cross_colour (R := FCP.BFSSFixed52ActualCoreBinding.actualColor g) ?_ ?_ h2 k j c).trans (h3 j c).symm
    · exact orth_of (FCP.BFSSFixed52ActualCoreBinding.actualColor_row g)
    · exact FCP.BFSSIBIG0B1NativeDetOne.originalAdjointColorMatrix_det_one g
  rw [v_apply, v_apply, cutoff_isometry ((G).boson g), h1, map_smul, L_Z, L_Z, FieldPowers.Z_gauge]

#print axioms v_invariant

end
end FCP.OddFamily
