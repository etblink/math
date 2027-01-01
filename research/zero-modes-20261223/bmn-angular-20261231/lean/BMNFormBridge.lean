import BMNThreeSquares
import BMNSymmetric
import BMNR1Form
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

theorem masslessH_symmetric (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (k : Fin 3) (h : ℝ) :
    CoreSymmetric (masslessH M k h) :=
  coreSymmetric_add (kinetic_symmetric M k) (coreSymmetric_real_smul (potential_symmetric M hG k) h)

theorem massiveHM_symmetric (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (k : Fin 3) (h m : ℝ) :
    CoreSymmetric (massiveHM M k h m) :=
  coreSymmetric_add (masslessH_symmetric M hG k h) (coreSymmetric_real_smul (mass_symmetric M k) m)

def expval (f : SmoothCore N) (A : SourceEnd N) : ℝ :=
  (inner ℂ (coreToL2 f) (coreToL2 (A f))).re

theorem expval_add (f : SmoothCore N) (A B : SourceEnd N) :
    expval f (A+B) = expval f A + expval f B := by
  simp [expval, LinearMap.add_apply, inner_add_right]

theorem expval_smul (f : SmoothCore N) (A : SourceEnd N) (r : ℝ) :
    expval f ((r : ℂ) • A) = r * expval f A := by
  simp only [expval, LinearMap.smul_apply, map_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem expval_square (f : SmoothCore N) (A : SourceEnd N) (ha : CoreSymmetric A) :
    expval f (A*A) = ‖coreToL2 (A f)‖^2 := by
  unfold expval
  change (inner ℂ (coreToL2 f) (coreToL2 (A (A f)))).re = _
  rw [← ha f (A f)]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem angular_expval_eq (M : AlgebraData N) (k : Fin 3) (f : SmoothCore N)
    (h01 : paperJ M 0 1 f = paperJ M 7 8 f)
    (h34 : paperJ M 3 4 f = paperJ M 7 8 f)
    (h56 : paperJ M 5 6 f = paperJ M 7 8 f) :
    expval f (angularTerm M k) =
      (![-1,-5,3] k : ℝ) * expval f (paperJ M 7 8) := by
  simp only [expval, angular_common_action M k f _ h01 h34 h56 rfl, rSum_eq,
    map_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Form comparison for the stated source operator and common massless
energy on one input. The angular equal-action hypotheses are explicit. -/
theorem three_forms (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i)
    (h m : ℝ) (f : SmoothCore N) (e : ℝ)
    (he : ∀ k, ‖coreToL2 (masslessH M k h f)‖^2 = e)
    (h01 : paperJ M 0 1 f = paperJ M 7 8 f)
    (h34 : paperJ M 3 4 f = paperJ M 7 8 f)
    (h56 : paperJ M 5 6 f = paperJ M 7 8 f) (k : Fin 3) :
    ‖coreToL2 (massiveHM M k h m f)‖^2 =
      (e + expval f (commonMass M h m)) + m * (![-1,-5,3] k : ℝ) * expval f (paperJ M 7 8) := by
  rw [← expval_square f _ (massiveHM_symmetric M hG k h m), massiveHM_square M hG]
  rw [expval_add, expval_add, expval_smul, expval_square f _ (masslessH_symmetric M hG k h), he,
    angular_expval_eq M k f h01 h34 h56, mul_assoc]

theorem signed_core_bound (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i)
    (h m : ℝ) (f : SmoothCore N) (e : ℝ)
    (he : ∀ k, ‖coreToL2 (masslessH M k h f)‖^2 = e)
    (h01 : paperJ M 0 1 f = paperJ M 7 8 f)
    (h34 : paperJ M 3 4 f = paperJ M 7 8 f)
    (h56 : paperJ M 5 6 f = paperJ M 7 8 f) :
    4*m*|expval f (paperJ M 7 8)| ≤ ‖coreToL2 (massiveHM M 0 h m f)‖^2 := by
  have H (k : Fin 3) := three_forms M hG h m f e he h01 h34 h56 k
  have H1 := H 1
  have H2 := H 2
  have H0 := H 0
  norm_num at H0 H1 H2
  rw [H0]
  have ha : 0 ≤ ‖coreToL2 (massiveHM M 1 h m f)‖^2 := sq_nonneg _
  have hb : 0 ≤ ‖coreToL2 (massiveHM M 2 h m f)‖^2 := sq_nonneg _
  rw [H1] at ha
  rw [H2] at hb
  have hh := FCP.BMNR1Form.signed_comparison (e + expval f (commonMass M h m))
    (expval f (paperJ M 7 8)) m (by linarith only [ha]) (by linarith only [hb])
  linarith only [hh]

/-- Half-integer weight bound on a single smooth-core component.
No claim that an arbitrary odd vector is already a weight vector. -/
theorem half_integer_core_bound (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i)
    (h m : ℝ) (hm : 0 ≤ m) (f : SmoothCore N) (e : ℝ)
    (he : ∀ k, ‖coreToL2 (masslessH M k h f)‖^2 = e)
    (h01 : paperJ M 0 1 f = paperJ M 7 8 f)
    (h34 : paperJ M 3 4 f = paperJ M 7 8 f)
    (h56 : paperJ M 5 6 f = paperJ M 7 8 f)
    (n : ℤ) (hn : paperJ M 7 8 f = (((n : ℝ) + 1/2 : ℝ) : ℂ) • f) :
    2*m*‖coreToL2 f‖^2 ≤ ‖coreToL2 (massiveHM M 0 h m f)‖^2 := by
  have H := signed_core_bound M hG h m f e he h01 h34 h56
  have heval : expval f (paperJ M 7 8) = ((n : ℝ) + 1/2) * ‖coreToL2 f‖^2 := by
    unfold expval
    rw [hn, map_smul, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (inner ℂ (coreToL2 f) (coreToL2 f)).re = ‖coreToL2 f‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  rw [heval, abs_mul, abs_of_nonneg (sq_nonneg ‖coreToL2 f‖)] at H
  have hh := mul_le_mul_of_nonneg_left (FCP.BMNR1Form.half_integer_abs n)
    (show 0 ≤ 4*m*‖coreToL2 f‖^2 by positivity)
  nlinarith only [hh, H]

#print axioms masslessH_symmetric
#print axioms massiveHM_symmetric
#print axioms expval_add
#print axioms expval_smul
#print axioms expval_square
#print axioms angular_expval_eq
#print axioms three_forms
#print axioms signed_core_bound

#print axioms half_integer_core_bound
