import SliceTypeBound
import CoreEstimate

/-! LOCAL CANDIDATE, not qualified. The orbital and the internal part of a rotation generator. In a small file of its own: in larger contexts the elaborator runs out of memory. -/
set_option autoImplicit false

namespace FCP.SpinSplit
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData

/-- The orbital part of the generator in the plane `(i, j)`. -/
def orbital {N : ℕ} (i j : Fin 9) (f : SmoothCore N) (x : Boson N) : Fermion N := ∑ a, ((x (i, a) : ℂ) • coordinateDerivative j a f x - (x (j, a) : ℂ) • coordinateDerivative i a f x)

/-- The part that acts on spin and fermions. -/
def spin {N : ℕ} (D : AlgebraData N) (i j : Fin 9) : Fermion N →L[ℂ] Fermion N := (Complex.I / 4) • FCP.CoreEstimate.fiberQuadratic D i j

theorem split_core {N : ℕ} (D : AlgebraData N) (i j : Fin 9) (f : SmoothCore N) (x : Boson N) : FCP.CoreRotation.rotation D i j f x = (-Complex.I) • orbital i j f x - spin D i j (f x) :=
  FCP.CoreEstimate.rotation_apply D i j f x

theorem transport {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] (ev : V → E) (hev : ∀ (c : ℂ) v, ev (c • v) = c • ev v) {A B : Module.End ℂ V} (h : A = B) {f : V} {w : ℂ} (hf : A f = w • f) {y : E} (hy : ev (B f) = y) : w • ev f = y := by
  rw [← hev, ← hf, h, hy]

theorem weight_split (D : AlgebraData 2) {i j : Fin 9} (hij : i ≠ j) {f : SmoothCore 2} {w : ℂ} (hf : FCP.SliceTypeBound.rot D i j f = w • f) (x : Boson 2) : w • f x = (-Complex.I) • orbital i j f x - spin D i j (f x) :=
  transport (fun g : SmoothCore 2 => g x) (fun _ _ => rfl) (FCP.SliceTypeBound.rot_eq D hij) hf (split_core D i j f x)

/-- The centrifugal estimate, abstractly. -/
theorem weight_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : E →L[ℂ] E) {y O : E} {w P : ℝ} (h : (w : ℂ) • y = (-Complex.I) • O - S y) (hP : ‖O‖ ^ 2 ≤ P) : max (w - ‖S‖) 0 ^ 2 * ‖y‖ ^ 2 ≤ P := by
  rcases le_total (w - ‖S‖) 0 with h0 | h0
  · rw [max_eq_right h0]; have := (sq_nonneg ‖O‖).trans hP; simpa using this
  rw [max_eq_left h0]
  have h3 : ‖(w : ℂ) • y‖ = |w| * ‖y‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h4 : ‖(-Complex.I) • O‖ = ‖O‖ := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h5 := norm_sub_le ((-Complex.I) • O) (S y)
  rw [← h, h3, h4] at h5
  have h6 := S.le_opNorm y
  have h7 := mul_le_mul_of_nonneg_right (le_abs_self w) (norm_nonneg y)
  have h8 : (w - ‖S‖) * ‖y‖ ≤ ‖O‖ := by linarith
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg _)) h8 2).trans hP

theorem weight_bound (D : AlgebraData 2) {i j : Fin 9} (hij : i ≠ j) {f : SmoothCore 2} {w : ℝ} (hf : FCP.SliceTypeBound.rot D i j f = (w : ℂ) • f) (x : Boson 2) {P : ℝ} (hP : ‖orbital i j f x‖ ^ 2 ≤ P) :
    max (w - ‖spin D i j‖) 0 ^ 2 * ‖f x‖ ^ 2 ≤ P := weight_norm (spin D i j) (weight_split D hij hf x) hP

#print axioms weight_split
#print axioms weight_bound
end
end FCP.SpinSplit
