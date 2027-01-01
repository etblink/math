import CoreDilation
import OAI.MathematicalPhysics.BFSS.GaugeCore

/-! UNCOMPILED draft. The pointwise-to-physicalSpace implication is
the converse of the existing invariantCore_equivariant lemma.
Do not import before building and checking the GaugeCore source cone. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory
variable {N : ℕ} {M : AlgebraData N} (G : M.GaugeData)

theorem invariant_of_equivariant (f : SmoothCore N)
    (h : ∀ (g : GaugeGroup N) (x : Boson N),
      f (G.boson g x) = G.fermion g (f x)) : f ∈ G.invariantCore := by
  change coreToL2 f ∈ G.physicalSpace
  apply (Submodule.mem_iInf _).mpr
  intro g
  change (G.bosonPullback g - G.fiberAction g) (coreToL2 f) = 0
  rw [LinearMap.sub_apply, sub_eq_zero]
  apply Lp.ext_iff.mpr
  have hb := Lp.coeFn_compMeasurePreserving (coreToL2 f) (G.boson g).measurePreserving
  have hf := ContinuousLinearMap.coeFn_compLp
    (G.fermion g).toContinuousLinearEquiv.toContinuousLinearMap (coreToL2 f)
  have ha := (coreToL2_ae f).comp_tendsto
    (G.boson g).measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [hb,hf,ha,coreToL2_ae f] with y hyb hyf hya hy
  exact hyb.trans (hya.trans ((h g y).trans ((congrArg (G.fermion g) hy).symm.trans hyf.symm)))

theorem dilate_invariant (s : ℝ) (hs : 0 < s) (f : G.invariantCore) :
    dilate s hs f.val ∈ G.invariantCore := by
  apply invariant_of_equivariant G
  intro g x
  exact dilate_equivariant s hs f.val (G.boson g).toLinearEquiv.toLinearMap
    (G.fermion g).toLinearEquiv.toLinearMap (G.invariantCore_equivariant f g) x

end FCP.BMNDilation
