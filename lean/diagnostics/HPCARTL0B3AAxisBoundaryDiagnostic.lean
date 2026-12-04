import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.C48C1A1aOriginalGaugeFockMajoranaAxisCovariance

/-!
Focused diagnostic only. Compare the existing donor's exact ColorIndex
carrier against the literal Fin 3 adapter. Do not import the failed
plane sum modules or attempt the double color expansion here.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B3AAxisBoundaryDiagnostic
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSC48C1A1aOriginalGaugeFockMajoranaAxisCovariance

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

def sourceAxis (j : Fin 8) (s : Fin 2) (b : ColorIndex 2) : Op :=
  sourceGammaRealLinear (sourceBlockColorAxis (j,s) b)

def sourceCoeff (g : GaugeGroup 2) (B b : ColorIndex 2) : ℂ :=
  (FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B b : ℝ)

/-- Probe S: use the exact donor color type and unfold just the two
interface definitions before applying the existing theorem. -/
theorem sourceAxis_covariant (g : GaugeGroup 2) (j : Fin 8)
    (s : Fin 2) (b : ColorIndex 2) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (sourceAxis j s b ψ) =
    ∑ B : ColorIndex 2, sourceCoeff g B b •
      sourceAxis j s B (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  unfold sourceAxis sourceCoeff
  exact originalGaugeUnitary_sourceGammaAxis_covariant g j s b ψ

#print axioms sourceAxis_covariant

def literalAxis (j : Fin 8) (s : Fin 2) (b : Fin 3) : Op :=
  sourceGammaRealLinear (sourceBlockColorAxis (j,s) b)

def literalCoeff (g : GaugeGroup 2) (B b : Fin 3) : ℂ :=
  (FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B b : ℝ)

/-- Probe F: explicitly change the finite sum binder back to the
source carrier before calling the donor, rather than ask the
elaborator to infer this conversion from the entire proof term. -/
theorem literalAxis_covariant (g : GaugeGroup 2) (j : Fin 8)
    (s : Fin 2) (b : Fin 3) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (literalAxis j s b ψ) =
    ∑ B : Fin 3, literalCoeff g B b •
      literalAxis j s B (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  change FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (sourceAxis j s b ψ) =
    ∑ B : ColorIndex 2, sourceCoeff g B b •
      sourceAxis j s B (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ)
  unfold sourceAxis sourceCoeff
  exact originalGaugeUnitary_sourceGammaAxis_covariant g j s b ψ

#print axioms literalAxis_covariant

/-- Probe I: confirm the two typed interfaces are definitionally the
same original axis, without involving any sum or unitary. -/
theorem literalAxis_eq_sourceAxis (j : Fin 8) (s : Fin 2)
    (b : Fin 3) : literalAxis j s b = sourceAxis j s b := rfl

#print axioms literalAxis_eq_sourceAxis

end
end FCP.BFSSHPCARTL0B3AAxisBoundaryDiagnostic
