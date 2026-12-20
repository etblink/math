import BFSSFixed52NativeClifford
import BFSSFixed52WeightAlgebra
import BFSSFixed52ChargeIBPWeightS
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

/-! FIXED52 native A bridge, operators (owner option B).

The native correction operators of the weighted charge identity at `W = ‖x‖²`, for every
`AlgebraData N` (symbolic `N`):

* `BtG M x e = Σ_d x_d A_{de} − 16 x_e`, `A_{de} = Σ_α T_{αd}† T_{αe}` (t and β), and
* `CVG M x = i Σ_d x_d G_d(x)`, `G_d(x) = Σ_α T_{αd}† B_α(x)` (v),

as real-linear maps, with:

* `native_charge_ibp_s`: the weighted identity at `‖x‖²` for the literal native charge
  (`kinetic_eq` + `charge_ibp_s`), and
* `corrS_eq`: the merged correction integrand in terms of `BtG`, `CVG`.

Both are stated and proved for symbolic `N`. On the fixed carrier `N = 2` the fermion dimension
`2^(8·colorDim 2)` becomes a literal. Elaborating generic-instance against handwritten statements
there drove the unifier into instance paths over `Fin 16777216` (memory > 11.8 GB, see the A memo).
At symbolic `N` the carrier stays opaque.

`Btn`, `Gop`, `CVn` are the `pairedAlgebraData` instances. All algebra is in
`BFSSFixed52WeightAlgebra`. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52NativeAOps

open scoped InnerProductSpace SchwartzMap
open MeasureTheory
open OAI.BFSSQuantum FCP.BFSSFixed52WeightAlgebra

noncomputable section

section General

variable {N : ℕ} (M : OAI.BFSSQuantum.AlgebraData N)

/-- The `β`/`t` correction operator, general `N`. -/
def BtG (X : Boson N) (e : SpaceIndex × ColorIndex N) : Fermion N →ₗ[ℝ] Fermion N :=
  btMap (fun d => X d) (fun d => FCP.BFSSFixed52ChargeIBP.Aop (FCP.BFSSFixed52NativeClifford.Tn M) d e)
    (16 * X e)

/-- `G_d(x) = Σ_α T_{αd}† B_α(x)`, general `N`. -/
def GopG (X : Boson N) (d : SpaceIndex × ColorIndex N) : Fermion N →L[ℂ] Fermion N :=
  ∑ α : SpinIndex, (ContinuousLinearMap.adjoint (FCP.BFSSFixed52NativeClifford.Tn M α d)).comp
    (FCP.BFSSMOLL2G0.potentialOperator M α X)

/-- The `v` correction operator, general `N`. -/
def CVG (X : Boson N) : Fermion N →ₗ[ℝ] Fermion N := cvMap (fun d => X d) (GopG M X)

theorem inner_BtG (X : Boson N) (e : SpaceIndex × ColorIndex N) (p w : Fermion N) :
    inner ℝ p (BtG M X e w) = ∑ d : SpaceIndex × ColorIndex N, X d * RCLike.re ⟪p,
        FCP.BFSSFixed52ChargeIBP.Aop (FCP.BFSSFixed52NativeClifford.Tn M) d e w⟫_ℂ -
      16 * X e * RCLike.re ⟪p, w⟫_ℂ :=
  inner_btMap _ _ _ p w

theorem GopG_apply (X : Boson N) (d : SpaceIndex × ColorIndex N) (w : Fermion N) :
    GopG M X d w = ∑ α : SpinIndex, ContinuousLinearMap.adjoint
      (FCP.BFSSFixed52NativeClifford.Tn M α d) (FCP.BFSSMOLL2G0.potentialOperator M α X w) :=
  sum_comp_apply _ _ w

theorem inner_CVG (X : Boson N) (p w : Fermion N) :
    inner ℝ p (CVG M X w) =
      ∑ d : SpaceIndex × ColorIndex N, X d * RCLike.re (Complex.I * ⟪p, GopG M X d w⟫_ℂ) :=
  inner_cvMap _ _ p w

set_option maxHeartbeats 2000000 in
/-- **Weighted native charge identity at `‖x‖²`**, general `N`. -/
theorem native_charge_ibp_s (psi : 𝓢(Boson N, Fermion N)) :
    (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson N, ‖x‖ ^ 2 *
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
          (-Complex.I * (M.gamma i α b : ℂ)) • M.theta b A (FCP.BFSSFixed52ChargeIBP.dpart (i, A) psi x)) +
          FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2 =
      (∫ x : Boson N, ‖x‖ ^ 2 * ((1 / 2 : ℝ) * ∑ d : SpaceIndex × ColorIndex N,
          ‖FCP.BFSSFixed52ChargeIBP.dpart d psi x‖ ^ 2 +
        FCP.BFSSFixed52NativeClifford.un M x * ‖psi x‖ ^ 2 +
        RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • FCP.BFSSFixed52NativeClifford.Zn M x (psi x)⟫_ℂ)) +
      ∫ x : Boson N, FCP.BFSSFixed52ChargeIBPWeightS.corrS psi (FCP.BFSSFixed52NativeClifford.Tn M)
        (FCP.BFSSFixed52NativeClifford.B_growth M) x := by
  have hint (α : SpinIndex) : (∫ x : Boson N, ‖x‖ ^ 2 *
      ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
        (-Complex.I * (M.gamma i α b : ℂ)) • M.theta b A (FCP.BFSSFixed52ChargeIBP.dpart (i, A) psi x)) +
        FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2) =
      ∫ x : Boson N, ‖x‖ ^ 2 * ‖(-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
        ∑ d : SpaceIndex × ColorIndex N, FCP.BFSSFixed52NativeClifford.Tn M α d
          (FCP.BFSSFixed52ChargeIBP.dpart d psi x) +
        FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (fun K => ‖x‖ ^ 2 * ‖K + FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2)
        (FCP.BFSSFixed52NativeClifford.kinetic_eq M α (fun d => FCP.BFSSFixed52ChargeIBP.dpart d psi x)))
  rw [Finset.sum_congr rfl fun α _ => hint α]
  exact FCP.BFSSFixed52ChargeIBPWeightS.charge_ibp_s psi (FCP.BFSSFixed52NativeClifford.Tn M)
    (FCP.BFSSMOLL2G0.potentialOperator M) (FCP.BFSSFixed52NativeClifford.B_growth M)
    (FCP.BFSSFixed52NativeClifford.un M) (FCP.BFSSFixed52NativeClifford.Zn M)
    (FCP.BFSSFixed52NativeClifford.hT_native M) (FCP.BFSSFixed52NativeClifford.hBB_native M)
    (FCP.BFSSFixed52NativeClifford.hskew_native M) (FCP.BFSSFixed52NativeClifford.hdiv_native M)

/-- The merged correction integrand in operator form, general `N`. -/
theorem corrS_eq (psi : 𝓢(Boson N, Fermion N)) (X : Boson N) :
    FCP.BFSSFixed52ChargeIBPWeightS.corrS psi (FCP.BFSSFixed52NativeClifford.Tn M)
        (FCP.BFSSFixed52NativeClifford.B_growth M) X =
      (-1 / 16 : ℝ) * ∑ e : SpaceIndex × ColorIndex N,
          inner ℝ (psi X) (BtG M X e (FCP.BFSSFixed52ChargeIBP.dpart e psi X)) +
        (-1 / (8 * Real.sqrt 2) : ℝ) * inner ℝ (psi X) (CVG M X (psi X)) := by
  rw [FCP.BFSSFixed52ChargeIBPWeightS.corrS]
  refine congrArg₂ (· + ·) (congrArg ((-1 / 16 : ℝ) * ·) (Finset.sum_congr rfl fun e _ => ?_))
    (congrArg ((-1 / (8 * Real.sqrt 2) : ℝ) * ·) ?_)
  · exact (re_inner_corr_t _ _ _ _ _).trans (inner_BtG M X e _ _).symm
  · rw [re_inner_corr_v, inner_CVG]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [FCP.BFSSFixed52ChargeIBP.Gd_apply, GopG_apply]

end General

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "Ix" => SpaceIndex × ColorIndex 2

/-- The native `β`/`t` correction operator (`pairedAlgebraData`). -/
abbrev Btn (X : Boson 2) (e : Ix) : Fermion 2 →ₗ[ℝ] Fermion 2 := BtG MPd X e

/-- `G_d(x)` for `pairedAlgebraData`. -/
abbrev Gop (X : Boson 2) (d : Ix) : Fermion 2 →L[ℂ] Fermion 2 := GopG MPd X d

/-- The native `v` correction operator (`pairedAlgebraData`). -/
abbrev CVn (X : Boson 2) : Fermion 2 →ₗ[ℝ] Fermion 2 := CVG MPd X

theorem inner_Btn (X : Boson 2) (e : Ix) (p w : Fermion 2) :
    inner ℝ p (Btn X e w) = ∑ d : Ix, X d * RCLike.re ⟪p, FCP.BFSSFixed52ChargeIBP.Aop
        (FCP.BFSSFixed52NativeClifford.Tn MPd) d e w⟫_ℂ - 16 * X e * RCLike.re ⟪p, w⟫_ℂ :=
  inner_BtG MPd X e p w

theorem Gop_apply (X : Boson 2) (d : Ix) (w : Fermion 2) :
    Gop X d w = ∑ α : SpinIndex, ContinuousLinearMap.adjoint (FCP.BFSSFixed52NativeClifford.Tn MPd α d)
      (FCP.BFSSMOLL2G0.potentialOperator MPd α X w) :=
  GopG_apply MPd X d w

theorem inner_CVn (X : Boson 2) (p w : Fermion 2) :
    inner ℝ p (CVn X w) = ∑ d : Ix, X d * RCLike.re (Complex.I * ⟪p, Gop X d w⟫_ℂ) :=
  inner_CVG MPd X p w

end

#print axioms native_charge_ibp_s
#print axioms corrS_eq
#print axioms inner_Btn
#print axioms inner_CVn
#print axioms Gop_apply

end FCP.BFSSFixed52NativeAOps
