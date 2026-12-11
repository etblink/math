import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaugeScalars
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG0AOriginalBosonGram
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection
import diagnostics.BFSSFixed52HilbertMassAudit

/-! Actual gauge action scalar invariance and conditional physical-space adapter. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory
open FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSIBIG0AOriginalBosonGram

private theorem rowGram_eq_originalGram (X : Boson 2) (i j : SpaceIndex) :
    rowGramMatrix (trialCoordinates X) i j = originalGram X i j := by
  rw [rowGramMatrix_apply, originalGram, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  change X (i, a) * X (j, a) = inner ℝ (X (i, a)) (X (j, a))
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem actual_boson_eq_g2a (g : GaugeGroup 2) (X : Boson 2) :
    pairedGaugeData.boson g X = FCP.BFSSSU2GaugeG2A.bosonGauge g X := by
  rw [pairedGaugeData_boson_exact]

theorem original_fixed52_rowGram_gauge (g : GaugeGroup 2) (X : Boson 2) :
    rowGramMatrix (trialCoordinates (pairedGaugeData.boson g X)) =
      rowGramMatrix (trialCoordinates X) := by
  ext i j
  rw [rowGram_eq_originalGram, rowGram_eq_originalGram, actual_boson_eq_g2a]
  exact originalGram_gauge g X i j

#print axioms original_fixed52_rowGram_gauge

theorem original_fixed52_gauge_scalar_invariants (g : GaugeGroup 2) (X : Boson 2) :
    invariantS (trialCoordinates (pairedGaugeData.boson g X)) = invariantS (trialCoordinates X) ∧
    invariantU (trialCoordinates (pairedGaugeData.boson g X)) = invariantU (trialCoordinates X) :=
  scalar_invariants_of_rowGram_eq (original_fixed52_rowGram_gauge g X)

#print axioms original_fixed52_gauge_scalar_invariants

/-- Pointwise equivariance of an actual representative gives membership in the literal physical submodule. -/
private theorem physical_mem_of_equivariant_rep {N : ℕ} {M : AlgebraData N}
    (G : M.GaugeData) (v : FullL2 N) (f : Boson N → Fermion N)
    (hv : (v : Boson N → Fermion N) =ᵐ[volume] f)
    (hf : ∀ (g : GaugeGroup N) (X : Boson N),
      f (G.boson g X) = G.fermion g (f X)) :
    v ∈ G.physicalSpace := by
  apply (Submodule.mem_iInf _).mpr
  intro g
  change (G.bosonPullback g - G.fiberAction g) v = 0
  rw [LinearMap.sub_apply, sub_eq_zero]
  apply Lp.ext
  have hb := Lp.coeFn_compMeasurePreserving v (G.boson g).measurePreserving
  have hc := ContinuousLinearMap.coeFn_compLp
    (G.fermion g).toContinuousLinearEquiv.toContinuousLinearMap v
  have ha := hv.comp_tendsto (G.boson g).measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [hb, hc, ha, hv] with x hbx hcx hax hx
  exact hbx.trans (hax.trans ((hf g x).trans ((congrArg (G.fermion g) hx).symm.trans hcx.symm)))

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial

def OriginalFixed52GaugeEquivariant : Prop :=
  ∀ (g : GaugeGroup 2) (X : Boson 2),
    originalGaussianTrial pairedAlgebraData originalFixed52Seed (pairedGaugeData.boson g X) =
      pairedGaugeData.fermion g (originalGaussianTrial pairedAlgebraData originalFixed52Seed X)

theorem original_fixed52_physical_of_gauge (h : OriginalFixed52GaugeEquivariant) :
    originalFixed52HilbertTrial ∈ pairedGaugeData.physicalSpace :=
  physical_mem_of_equivariant_rep pairedGaugeData originalFixed52HilbertTrial _
    original_fixed52_hilbert_representative h

#print axioms original_fixed52_physical_of_gauge

theorem normalized_fixed52_physical_of_gauge (h : OriginalFixed52GaugeEquivariant) :
    normalizedFixed52HilbertTrial ∈ pairedGaugeData.physicalSpace := by
  unfold normalizedFixed52HilbertTrial
  change ((↑(‖originalFixed52HilbertTrial‖⁻¹) : ℂ) • originalFixed52HilbertTrial) ∈
    pairedGaugeData.physicalSpace
  exact Submodule.smul_mem _ _ (original_fixed52_physical_of_gauge h)

#print axioms normalized_fixed52_physical_of_gauge

end
end FCP.BFSSFixed52Independent
