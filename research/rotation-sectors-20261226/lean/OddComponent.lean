import CoreGenerator
import GaugeHalfTurn
import CoreEstimate
import FrameField

/-! LOCAL CANDIDATE, not qualified. Obligation D3 of `PROOF_OBLIGATION_ODD` for the original paired SU(2) model and the frozen direction 8.

Smooth core functions of type `(ℓ,0,0,0)`, `ℓ` odd, invariant under the colour half-turns that reverse the frozen colour, have no component in the lowest frozen level, for every value of the coordinates along the frozen direction. With `SliceGap` their frozen energy is at least `√2 r / 2C`. Nothing here about the spectrum. -/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace FCP.OddComponent
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.GaussianGap FCP.FibreGap FCP.SliceGap FCP.SliceBound FCP.HalfTurnPhase FCP.SliceTurn FCP.OddAverage FCP.CoreGenerator FCP.WeightRestriction FCP.LightInvariants FCP.LevelSymmetry
open FCP.SliceTypeBound (rot rot_eq)

section Variable
variable (A : AlgebraData 2) (hg : ∀ i, A.gamma i = FCP.BFSSGamma9.gamma i) (r : ℝ) (c : Fin 3)

theorem component_avg (f : SmoothCore 2) (s : Par act) : component r c A f s = low A.theta c (avg r c (√2 * r) (f : B → Fermion 2) s) := rfl

theorem i_smul_zero {F : Type*} [AddCommGroup F] [Module ℂ F] {y : F} (h : Complex.I • y = 0) : y = 0 := (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero

theorem component_add (f f' : SmoothCore 2) (s : Par act) : component r c A (f + f') s = component r c A f s + component r c A f' s := by
  rw [component_avg, component_avg, component_avg, ← low_add, ← avg_add r c (√2 * r) f.continuous f.hasCompactSupport f'.continuous f'.hasCompactSupport s]; rfl

theorem component_smul (t : ℂ) (f : SmoothCore 2) (s : Par act) : component r c A (t • f) s = t • component r c A f s := by
  rw [component_avg, component_avg, ← low_smul (FCP.SliceGap.theta_car A) (FCP.SliceGap.theta_symm A), ← avg_smul]; rfl

theorem component_zero (s : Par act) : component r c A 0 s = 0 := by
  have h := component_add A r c 0 0 s
  rw [add_zero] at h
  exact left_eq_add.mp h

include hg in
/-- The space of core functions without component in the lowest level is stable under the rotations fixing axis 8. -/
theorem component_stable {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (f : SmoothCore 2) (h : ∀ s, component r c A f s = 0) (s : Par act) : component r c A (rot A i j f) s = 0 := by
  by_cases hij : i = j
  · have h0 : rot A i j = 0 := by
      subst hij
      have h1 := (FCP.FrameField.rot_rotations A).anti i i
      have h2 : (2 : ℂ) • rot A i i = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [h0]; exact component_zero A r c s
  · have h1 := stable (FCP.SliceGap.theta_car A) (FCP.SliceGap.theta_symm A) r c (√2 * r) (core_contDiff f) f.hasCompactSupport hi hj hij s (h s)
    have h2 : gen A.theta c i j (f : B → Fermion 2) = fun x => Complex.I • rot A i j f x := funext fun x => gen_eq A hg c hij f x
    rw [h2, avg_smul, low_smul (FCP.SliceGap.theta_car A) (FCP.SliceGap.theta_symm A)] at h1
    have h3 := i_smul_zero h1
    rw [component_avg]; exact h3

/-- Core functions without component in the lowest level. -/
def Without : Submodule ℂ (SmoothCore 2) where
  carrier := {f | ∀ s, component r c A f s = 0}
  zero_mem' := component_zero A r c
  add_mem' h k s := by rw [component_add, h s, k s, add_zero]
  smul_mem' t f h s := by rw [component_smul, h s, smul_zero]

include hg in
/-- One highest-weight function, `sym` in terms of the product of Majoranas. -/
theorem component_odd {v : SmoothCore 2} {ℓ : ℤ} (hℓ : Odd ℓ) (eigen : rot A 8 7 v = (ℓ : ℂ) • v) (zero : ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → rot A i j v = 0)
    (Γ : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → B ≃ₗᵢ[ℝ] B) (hΓ : ∀ u v h x k a, Γ u v h x (k, a) = ∑ b : Fin 3, turnMatrix (HalfTurnPhase.axis c u v) a b * x (k, b)) (sym : ∀ u v' h x, v (Γ u v' h x) = halfAbout A.theta c u v' (v x))
    (flip : B ≃ₗᵢ[ℝ] B) (hflip : ∀ x k a, flip x (k, a) = sg k * x (k, a)) (s : Par act) : component r c A v s = 0 := by
  have hμ : Complex.exp (Complex.I * ℓ * Real.pi) = -1 := by
    rw [show Complex.I * ℓ * Real.pi = ℓ * (Real.pi * Complex.I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I, hℓ.neg_one_zpow]
  refine odd_average r c (core_contDiff v) v.hasCompactSupport (√2 * r) hμ (FCP.SliceGap.theta_car A) (FCP.SliceGap.theta_symm A) (fun i j hij x => ?_) (fun x => ?_) Γ hΓ sym flip hflip s
  · have h1 : i ≠ 8 ∧ i ≠ 7 ∧ j ≠ 8 ∧ j ≠ 7 ∧ i ≠ j := by clear * - hij; revert i j; decide
    rw [gen_eq A hg c h1.2.2.2.2, zero i j h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1]
    exact smul_zero _
  · rw [gen_eq A hg c (by decide), eigen, ← smul_smul]; rfl
end Variable

section Main
local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

theorem gamma_paired (i : Fin 9) : (M).gamma i = FCP.BFSSGamma9.gamma i := rfl

/-- `-1` on the axes 7 and 8, as an isometry. -/
def flip : B ≃ₗᵢ[ℝ] B := LinearIsometryEquiv.piLpCongrRight 2 fun p : Fin 9 × Fin 3 => if p.1 = 7 ∨ p.1 = 8 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flip_apply (x : B) (k : Fin 9) (a : Fin 3) : flip x (k, a) = sg k * x (k, a) := by
  change (if k = 7 ∨ k = 8 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) (x (k, a)) = _
  unfold sg; split_ifs <;> simp

theorem gauge_coordinates (c : Fin 3) {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (x : B) (k : Fin 9) (a : Fin 3) : (G).boson (FCP.GaugeHalfTurn.element c h) x (k, a) = ∑ b : Fin 3, turnMatrix (HalfTurnPhase.axis c u v) a b * x (k, b) := by
  refine (FCP.BFSSFixed52ActualCoreBinding.actualColor_coordinates (FCP.GaugeHalfTurn.element c h) x k a).trans ?_
  exact Finset.sum_congr rfl fun b _ => congrArg (· * x (k, b)) (FCP.Transport.half_adjoint ((axis_unit c).trans h) a b)

/-- **Highest-weight functions of odd type.** `sym` is invariance under the colour half-turns that reverse colour `c`; it follows from gauge invariance, and also holds for a gauge-invariant function times a cut-off with that symmetry. -/
structure OddWeight (c : Fin 3) (v : SmoothCore 2) : Prop where
  eigen : ∃ ℓ : ℤ, Odd ℓ ∧ rot M 8 7 v = (ℓ : ℂ) • v
  raise : ∀ k, k ≠ 8 → k ≠ 7 → rot M 8 k v = (-Complex.I) • rot M 7 k v
  zero : ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → rot M i j v = 0
  sym : ∀ u v' (h : u ^ 2 + v' ^ 2 = 1) (x : B), v ((G).boson (FCP.GaugeHalfTurn.element c h) x) = (G).fermion (FCP.GaugeHalfTurn.element c h) (v x)

/-- **No component in the lowest level, for the whole module** generated by highest-weight functions of odd type under all rotations. -/
theorem odd_module (r : ℝ) (c : Fin 3) {X : Set (SmoothCore 2)} (hX : ∀ v ∈ X, OddWeight c v) : ∀ f ∈ generated (rot M) (fun _ => True) X, ∀ s, component r c M f s = 0 := by
  rw [generated_eq (FCP.FrameField.rot_rotations M) (o := 8) (p := 7) (by decide) (fun v hv => let ⟨ℓ, _, h⟩ := (hX v hv).eigen; ⟨_, h⟩) fun v hv => (hX v hv).raise]
  have hle : generated (rot M) (fun a => a ≠ 8) X ≤ Without M r c := by
    refine generated_le (fun v hv => ?_) fun i j hi hj f hf => component_stable M gamma_paired r c hi hj f hf
    obtain ⟨ℓ, hℓ, h⟩ := (hX v hv).eigen
    refine component_odd M gamma_paired r c hℓ h (hX v hv).zero (fun u v' h => (G).boson (FCP.GaugeHalfTurn.element c h)) (fun u v' h => gauge_coordinates c h) (fun u v' h x => ?_) flip flip_apply
    refine ((hX v hv).sym u v' h x).trans ?_
    exact congrArg (fun T : Module.End ℂ (Fermion 2) => T (v x)) (FCP.GaugeHalfTurn.gauge_half c h)
  exact fun f hf => hle hf

/-- **The frozen energy on slices along axis 8, odd type.** -/
theorem odd_slice {r : ℝ} (hr : 0 < r) (c : Fin 3) {X : Set (SmoothCore 2)} (hX : ∀ v ∈ X, OddWeight c v) (f : SmoothCore 2) (hf : f ∈ generated (rot M) (fun _ => True) X) :
    √2 * r * ∫ y, ‖f (emb 8 r c y)‖ ^ 2 ≤ 2 * FCP.FrozenGap.C (Osc act) * FCP.SliceField.frozenEnergy 8 r c M f := slice_gap r c hr f (odd_module r c hX f hf)
end Main

#print axioms component_stable
#print axioms component_odd
#print axioms odd_module
#print axioms odd_slice
#print axioms gauge_coordinates
end
end FCP.OddComponent
