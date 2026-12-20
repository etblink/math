import BFSSFixed52ChargeIBPWeighted
import BFSSFixed52WeightAlgebra

/-! FIXED52 O4 at the weight `s = ‖x‖²` (owner option B).

For the abstract data of `charge_ibp_weighted` and `W x = ‖x‖²` (`∂_d W = 2 x_d`), the three
correction terms combine into one integral (`charge_ibp_s`):

  `(1/16) Σ_α ∫ ‖x‖² ‖Q_α ψ‖² = ∫ ‖x‖² (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + Re⟪ψ, (Z/√2) ψ⟫) + ∫ corrS`,

  `corrS x = −(1/16) Σ_e Re⟪ψ, B_e(x) ∂_e ψ⟫ − (1/(8√2)) Re⟪ψ, i Σ_d x_d G_d⟫`,

with `B_e(x) = Σ_d x_d A_{de} − 16 x_e`. Each correction integrand is integrable (`dwint`).
Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false

noncomputable section

namespace FCP.BFSSFixed52ChargeIBPWeightS

open MeasureTheory SchwartzMap FCP.BFSSFixed52ChargeIBP FCP.BFSSFixed52ChargeIBPWeighted
open FCP.BFSSFixed52WeightAlgebra
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ ι

theorem normsq_tg : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by
  fun_prop

theorem dW_normsq (d : ι) (x : E) : dW (fun x : E => ‖x‖ ^ 2) d x = 2 * x d := by
  rw [dW, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  simp [ed, EuclideanSpace.inner_single_right]

theorem re_ofReal_mul' (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by
  rw [RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]

variable {S : Type*} [Fintype S]
variable (psi : 𝓢(EuclideanSpace ℝ ι, V)) (T : S → ι → V →L[ℂ] V)

/-- The combined `s`-weight correction integrand. -/
def corrS {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth) (x : E) : ℝ :=
  (-1 / 16 : ℝ) * ∑ e : ι, RCLike.re ⟪psi x,
      ((∑ d : ι, (x d : ℂ) • Aop T d e) - ((16 * x e : ℝ) : ℂ) • (1 : V →L[ℂ] V)) (dpart e psi x)⟫_ℂ +
    (-1 / (8 * Real.sqrt 2) : ℝ) *
      RCLike.re ⟪psi x, Complex.I • ∑ d : ι, (x d : ℂ) • Gd psi T hB d x⟫_ℂ

theorem charge_ibp_s (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth)
    (u : E → ℝ) (Z : E → V →L[ℂ] V)
    (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x) :
    (1 / 16 : ℝ) * ∑ α, ∫ x : E, ‖x‖ ^ 2 *
        ‖(-Complex.I / (Real.sqrt 2 : ℂ)) • ∑ d : ι, T α d (dpart d psi x) + B α x (psi x)‖ ^ 2 =
      (∫ x : E, ‖x‖ ^ 2 * ((1 / 2 : ℝ) * ∑ d : ι, ‖dpart d psi x‖ ^ 2 + u x * ‖psi x‖ ^ 2 +
        RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ)) +
      ∫ x : E, corrS psi T hB x := by
  rw [charge_ibp_weighted psi T B hB u Z hT hBB hskew hdiv normsq_tg, add_sub_assoc,
    add_sub_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  set W : E → ℝ := fun x : E => ‖x‖ ^ 2 with hWdef
  have hW : W.HasTemperateGrowth := normsq_tg
  have i1 (d : ι) : Integrable (fun x => dW W d x * RCLike.re ⟪psi x, dpart d psi x⟫_ℂ) :=
    (dwint hW d psi (dpart d psi)).re.congr
      (Filter.Eventually.of_forall fun x => re_ofReal_mul' _ _)
  have i2 (d e : ι) : Integrable (fun x => dW W d x * RCLike.re ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) :=
    (dwint hW d psi (cop (Aop T d e) (dpart e psi))).re.congr
      (Filter.Eventually.of_forall fun x => re_ofReal_mul' _ _)
  have i3 (d : ι) : Integrable (fun x => dW W d x *
      RCLike.re (Complex.I * ⟪psi x, Gd psi T hB d x⟫_ℂ)) :=
    ((dwint hW d psi (Gd psi T hB d)).const_mul Complex.I).re.congr
      (Filter.Eventually.of_forall fun x => by
        simp only
        rw [mul_left_comm, re_ofReal_mul'])
  rw [← integral_finsetSum _ fun d _ => i1 d, ← integral_finsetSum _ fun d _ => i3 d]
  have h2 : (∑ d : ι, ∑ e : ι,
      ∫ x, dW W d x * RCLike.re ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) =
      ∫ x, ∑ d : ι, ∑ e : ι, dW W d x * RCLike.re ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ := by
    rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => i2 d e]
    exact Finset.sum_congr rfl fun d _ => (integral_finsetSum _ fun e _ => i2 d e).symm
  have hA : Integrable (fun x => (1 / 2 : ℝ) * ∑ d : ι, dW W d x * RCLike.re ⟪psi x, dpart d psi x⟫_ℂ -
      (1 / 32 : ℝ) * ∑ d : ι, ∑ e : ι, dW W d x * RCLike.re ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) :=
    ((integrable_finsetSum _ fun d _ => i1 d).const_mul _).sub
      ((integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => i2 d e).const_mul _)
  rw [h2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_finsetSum _ fun d _ => i1 d).const_mul _)
      ((integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => i2 d e).const_mul _),
    ← integral_sub hA ((integrable_finsetSum _ fun d _ => i3 d).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hWdef, dW_normsq]
  rw [weight_corr_sum (fun d => x d) (fun d => RCLike.re ⟪psi x, dpart d psi x⟫_ℂ)
    (fun d e => RCLike.re ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ)
    (fun d => RCLike.re (Complex.I * ⟪psi x, Gd psi T hB d x⟫_ℂ)), corrS,
    re_inner_corr_v (fun d => x d) (fun d => Gd psi T hB d x) (psi x)]
  refine congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun e _ => ?_)) rfl
  exact (re_inner_corr_t (fun d => x d) (fun d => Aop T d e) (16 * x e) (psi x) (dpart e psi x)).symm


#print axioms dW_normsq
#print axioms charge_ibp_s

end FCP.BFSSFixed52ChargeIBPWeightS
