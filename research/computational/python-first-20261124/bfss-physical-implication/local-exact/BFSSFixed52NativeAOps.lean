import BFSSFixed52NativeClifford
import BFSSFixed52WeightAlgebra
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

/-! FIXED52 native A bridge, operators (owner option B): the native correction operators of the
weighted charge identity at `W = s` for `pairedAlgebraData`,

* `Btn x e = Σ_d x_d A_{de} − 16 x_e`, `A_{de} = Σ_α T_{αd}† T_{αe}` (t and β), and
* `CVn x = i Σ_d x_d Σ_α T_{αd}† B_α(x)` (v),

as real-linear maps, with their real inner products. All algebra is done generically in
`BFSSFixed52WeightAlgebra`; this module only instantiates it (the native fermion space has
dimension `2²⁴`, so no simplification runs on it here). Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52NativeAOps

open scoped InnerProductSpace
open OAI.BFSSQuantum FCP.BFSSFixed52WeightAlgebra

noncomputable section

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "Ix" => SpaceIndex × ColorIndex 2

/-- The native `β`/`t` correction operator. -/
def Btn (X : Boson 2) (e : Ix) : Fermion 2 →ₗ[ℝ] Fermion 2 :=
  btMap (fun d => X d) (fun d => FCP.BFSSFixed52ChargeIBP.Aop (FCP.BFSSFixed52NativeClifford.Tn MPd) d e)
    (16 * X e)

/-- `G_d(x) = Σ_α T_{αd}† B_α(x)`. -/
def Gop (X : Boson 2) (d : Ix) : Fermion 2 →L[ℂ] Fermion 2 :=
  ∑ α : SpinIndex, (ContinuousLinearMap.adjoint (FCP.BFSSFixed52NativeClifford.Tn MPd α d)).comp
    (FCP.BFSSMOLL2G0.potentialOperator MPd α X)

/-- The native `v` correction operator. -/
def CVn (X : Boson 2) : Fermion 2 →ₗ[ℝ] Fermion 2 := cvMap (fun d => X d) (Gop X)

theorem inner_Btn (X : Boson 2) (e : Ix) (p w : Fermion 2) :
    inner ℝ p (Btn X e w) = ∑ d : Ix, X d * RCLike.re ⟪p, FCP.BFSSFixed52ChargeIBP.Aop
        (FCP.BFSSFixed52NativeClifford.Tn MPd) d e w⟫_ℂ - 16 * X e * RCLike.re ⟪p, w⟫_ℂ :=
  inner_btMap _ _ _ p w

theorem Gop_apply (X : Boson 2) (d : Ix) (w : Fermion 2) :
    Gop X d w = ∑ α : SpinIndex, ContinuousLinearMap.adjoint (FCP.BFSSFixed52NativeClifford.Tn MPd α d)
      (FCP.BFSSMOLL2G0.potentialOperator MPd α X w) :=
  sum_comp_apply _ _ w

theorem inner_CVn (X : Boson 2) (p w : Fermion 2) :
    inner ℝ p (CVn X w) = ∑ d : Ix, X d * RCLike.re (Complex.I * ⟪p, Gop X d w⟫_ℂ) :=
  inner_cvMap _ _ p w

end


#print axioms inner_Btn
#print axioms inner_CVn
#print axioms Gop_apply

end FCP.BFSSFixed52NativeAOps
