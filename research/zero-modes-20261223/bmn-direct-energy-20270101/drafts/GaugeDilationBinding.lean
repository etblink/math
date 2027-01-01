import FixedSpaceDilation
import OAI.MathematicalPhysics.BFSS.GaugeCore

/-! UNCOMPILED: thin literal GaugeData specialization. The generic
kernel-intersection theorem has been independently checked; the actual
GaugeCore import is covered by the prior reviewer receipt, but its
reviewer-built object is not in the current workspace. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
variable {N : ℕ} {M : AlgebraData N} (G : M.GaugeData)

theorem gauge_dilate_iff (s : ℝ) (hs : 0 < s) (f : SmoothCore N) :
    dilate s hs f ∈ G.invariantCore ↔ f ∈ G.invariantCore :=
  dilation_fixedCore_iff (fun g : GaugeGroup N => G.boson g)
    (fun g : GaugeGroup N => G.fermion g) s hs f

#print axioms gauge_dilate_iff
end FCP.BMNDilation
