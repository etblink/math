import diagnostics.BFSSFixed52ColorTemplatePilotAudit

/-! Direct comparison on exactly the same frozen masks as the template pilot. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

open scoped BigOperators

/-- Keep the exact ordered source term, including its original Majorana phase. -/
private def pilotDirectTerm (p : Fin 3) (m : Fin 4) (s : SpinIndex) : ℤ :=
  colorPhaseSign s *
    colorPairByte (fun j => seedCoefficient j.val)
      (arithmeticLabel s (pilotColorA p)) (arithmeticLabel s (pilotColorB p))
      (pilotColorMask p m)

private theorem pilot_direct_eq_sum (p : Fin 3) (m : Fin 4) :
    colorByteResidual (fun j => seedCoefficient j.val) (pilotColorA p) (pilotColorB p)
      (pilotColorMask p m) = ∑ s : SpinIndex, pilotDirectTerm p m s := rfl

/- Each closed computation is checked independently; no reliance on a template
   zero theorem in the direct evaluation. The tables are checked, not assumed. -/

private def directTable_0_0 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_0_0 :
    pilotDirectTerm 0 0 0 = directTable_0_0 0 := by
  decide +kernel

private theorem directTerm_0_0_1 :
    pilotDirectTerm 0 0 1 = directTable_0_0 1 := by
  decide +kernel

private theorem directTerm_0_0_2 :
    pilotDirectTerm 0 0 2 = directTable_0_0 2 := by
  decide +kernel

private theorem directTerm_0_0_3 :
    pilotDirectTerm 0 0 3 = directTable_0_0 3 := by
  decide +kernel

private theorem directTerm_0_0_4 :
    pilotDirectTerm 0 0 4 = directTable_0_0 4 := by
  decide +kernel

private theorem directTerm_0_0_5 :
    pilotDirectTerm 0 0 5 = directTable_0_0 5 := by
  decide +kernel

private theorem directTerm_0_0_6 :
    pilotDirectTerm 0 0 6 = directTable_0_0 6 := by
  decide +kernel

private theorem directTerm_0_0_7 :
    pilotDirectTerm 0 0 7 = directTable_0_0 7 := by
  decide +kernel

private theorem directTerm_0_0_8 :
    pilotDirectTerm 0 0 8 = directTable_0_0 8 := by
  decide +kernel

private theorem directTerm_0_0_9 :
    pilotDirectTerm 0 0 9 = directTable_0_0 9 := by
  decide +kernel

private theorem directTerm_0_0_10 :
    pilotDirectTerm 0 0 10 = directTable_0_0 10 := by
  decide +kernel

private theorem directTerm_0_0_11 :
    pilotDirectTerm 0 0 11 = directTable_0_0 11 := by
  decide +kernel

private theorem directTerm_0_0_12 :
    pilotDirectTerm 0 0 12 = directTable_0_0 12 := by
  decide +kernel

private theorem directTerm_0_0_13 :
    pilotDirectTerm 0 0 13 = directTable_0_0 13 := by
  decide +kernel

private theorem directTerm_0_0_14 :
    pilotDirectTerm 0 0 14 = directTable_0_0 14 := by
  decide +kernel

private theorem directTerm_0_0_15 :
    pilotDirectTerm 0 0 15 = directTable_0_0 15 := by
  decide +kernel

private theorem directTableSum_0_0 : (∑ s : SpinIndex, directTable_0_0 s) = 0 := by
  decide +kernel


private def directTable_0_1 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 42, 42, -42, -42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_1_0 :
    pilotDirectTerm 0 1 0 = directTable_0_1 0 := by
  decide +kernel

private theorem directTerm_0_1_1 :
    pilotDirectTerm 0 1 1 = directTable_0_1 1 := by
  decide +kernel

private theorem directTerm_0_1_2 :
    pilotDirectTerm 0 1 2 = directTable_0_1 2 := by
  decide +kernel

private theorem directTerm_0_1_3 :
    pilotDirectTerm 0 1 3 = directTable_0_1 3 := by
  decide +kernel

private theorem directTerm_0_1_4 :
    pilotDirectTerm 0 1 4 = directTable_0_1 4 := by
  decide +kernel

private theorem directTerm_0_1_5 :
    pilotDirectTerm 0 1 5 = directTable_0_1 5 := by
  decide +kernel

private theorem directTerm_0_1_6 :
    pilotDirectTerm 0 1 6 = directTable_0_1 6 := by
  decide +kernel

private theorem directTerm_0_1_7 :
    pilotDirectTerm 0 1 7 = directTable_0_1 7 := by
  decide +kernel

private theorem directTerm_0_1_8 :
    pilotDirectTerm 0 1 8 = directTable_0_1 8 := by
  decide +kernel

private theorem directTerm_0_1_9 :
    pilotDirectTerm 0 1 9 = directTable_0_1 9 := by
  decide +kernel

private theorem directTerm_0_1_10 :
    pilotDirectTerm 0 1 10 = directTable_0_1 10 := by
  decide +kernel

private theorem directTerm_0_1_11 :
    pilotDirectTerm 0 1 11 = directTable_0_1 11 := by
  decide +kernel

private theorem directTerm_0_1_12 :
    pilotDirectTerm 0 1 12 = directTable_0_1 12 := by
  decide +kernel

private theorem directTerm_0_1_13 :
    pilotDirectTerm 0 1 13 = directTable_0_1 13 := by
  decide +kernel

private theorem directTerm_0_1_14 :
    pilotDirectTerm 0 1 14 = directTable_0_1 14 := by
  decide +kernel

private theorem directTerm_0_1_15 :
    pilotDirectTerm 0 1 15 = directTable_0_1 15 := by
  decide +kernel

private theorem directTableSum_0_1 : (∑ s : SpinIndex, directTable_0_1 s) = 0 := by
  decide +kernel


private def directTable_0_2 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, -42, -42, 42, 42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_2_0 :
    pilotDirectTerm 0 2 0 = directTable_0_2 0 := by
  decide +kernel

private theorem directTerm_0_2_1 :
    pilotDirectTerm 0 2 1 = directTable_0_2 1 := by
  decide +kernel

private theorem directTerm_0_2_2 :
    pilotDirectTerm 0 2 2 = directTable_0_2 2 := by
  decide +kernel

private theorem directTerm_0_2_3 :
    pilotDirectTerm 0 2 3 = directTable_0_2 3 := by
  decide +kernel

private theorem directTerm_0_2_4 :
    pilotDirectTerm 0 2 4 = directTable_0_2 4 := by
  decide +kernel

private theorem directTerm_0_2_5 :
    pilotDirectTerm 0 2 5 = directTable_0_2 5 := by
  decide +kernel

private theorem directTerm_0_2_6 :
    pilotDirectTerm 0 2 6 = directTable_0_2 6 := by
  decide +kernel

private theorem directTerm_0_2_7 :
    pilotDirectTerm 0 2 7 = directTable_0_2 7 := by
  decide +kernel

private theorem directTerm_0_2_8 :
    pilotDirectTerm 0 2 8 = directTable_0_2 8 := by
  decide +kernel

private theorem directTerm_0_2_9 :
    pilotDirectTerm 0 2 9 = directTable_0_2 9 := by
  decide +kernel

private theorem directTerm_0_2_10 :
    pilotDirectTerm 0 2 10 = directTable_0_2 10 := by
  decide +kernel

private theorem directTerm_0_2_11 :
    pilotDirectTerm 0 2 11 = directTable_0_2 11 := by
  decide +kernel

private theorem directTerm_0_2_12 :
    pilotDirectTerm 0 2 12 = directTable_0_2 12 := by
  decide +kernel

private theorem directTerm_0_2_13 :
    pilotDirectTerm 0 2 13 = directTable_0_2 13 := by
  decide +kernel

private theorem directTerm_0_2_14 :
    pilotDirectTerm 0 2 14 = directTable_0_2 14 := by
  decide +kernel

private theorem directTerm_0_2_15 :
    pilotDirectTerm 0 2 15 = directTable_0_2 15 := by
  decide +kernel

private theorem directTableSum_0_2 : (∑ s : SpinIndex, directTable_0_2 s) = 0 := by
  decide +kernel


private def directTable_0_3 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_3_0 :
    pilotDirectTerm 0 3 0 = directTable_0_3 0 := by
  decide +kernel

private theorem directTerm_0_3_1 :
    pilotDirectTerm 0 3 1 = directTable_0_3 1 := by
  decide +kernel

private theorem directTerm_0_3_2 :
    pilotDirectTerm 0 3 2 = directTable_0_3 2 := by
  decide +kernel

private theorem directTerm_0_3_3 :
    pilotDirectTerm 0 3 3 = directTable_0_3 3 := by
  decide +kernel

private theorem directTerm_0_3_4 :
    pilotDirectTerm 0 3 4 = directTable_0_3 4 := by
  decide +kernel

private theorem directTerm_0_3_5 :
    pilotDirectTerm 0 3 5 = directTable_0_3 5 := by
  decide +kernel

private theorem directTerm_0_3_6 :
    pilotDirectTerm 0 3 6 = directTable_0_3 6 := by
  decide +kernel

private theorem directTerm_0_3_7 :
    pilotDirectTerm 0 3 7 = directTable_0_3 7 := by
  decide +kernel

private theorem directTerm_0_3_8 :
    pilotDirectTerm 0 3 8 = directTable_0_3 8 := by
  decide +kernel

private theorem directTerm_0_3_9 :
    pilotDirectTerm 0 3 9 = directTable_0_3 9 := by
  decide +kernel

private theorem directTerm_0_3_10 :
    pilotDirectTerm 0 3 10 = directTable_0_3 10 := by
  decide +kernel

private theorem directTerm_0_3_11 :
    pilotDirectTerm 0 3 11 = directTable_0_3 11 := by
  decide +kernel

private theorem directTerm_0_3_12 :
    pilotDirectTerm 0 3 12 = directTable_0_3 12 := by
  decide +kernel

private theorem directTerm_0_3_13 :
    pilotDirectTerm 0 3 13 = directTable_0_3 13 := by
  decide +kernel

private theorem directTerm_0_3_14 :
    pilotDirectTerm 0 3 14 = directTable_0_3 14 := by
  decide +kernel

private theorem directTerm_0_3_15 :
    pilotDirectTerm 0 3 15 = directTable_0_3 15 := by
  decide +kernel

private theorem directTableSum_0_3 : (∑ s : SpinIndex, directTable_0_3 s) = 0 := by
  decide +kernel


private def directTable_1_0 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_0_0 :
    pilotDirectTerm 1 0 0 = directTable_1_0 0 := by
  decide +kernel

private theorem directTerm_1_0_1 :
    pilotDirectTerm 1 0 1 = directTable_1_0 1 := by
  decide +kernel

private theorem directTerm_1_0_2 :
    pilotDirectTerm 1 0 2 = directTable_1_0 2 := by
  decide +kernel

private theorem directTerm_1_0_3 :
    pilotDirectTerm 1 0 3 = directTable_1_0 3 := by
  decide +kernel

private theorem directTerm_1_0_4 :
    pilotDirectTerm 1 0 4 = directTable_1_0 4 := by
  decide +kernel

private theorem directTerm_1_0_5 :
    pilotDirectTerm 1 0 5 = directTable_1_0 5 := by
  decide +kernel

private theorem directTerm_1_0_6 :
    pilotDirectTerm 1 0 6 = directTable_1_0 6 := by
  decide +kernel

private theorem directTerm_1_0_7 :
    pilotDirectTerm 1 0 7 = directTable_1_0 7 := by
  decide +kernel

private theorem directTerm_1_0_8 :
    pilotDirectTerm 1 0 8 = directTable_1_0 8 := by
  decide +kernel

private theorem directTerm_1_0_9 :
    pilotDirectTerm 1 0 9 = directTable_1_0 9 := by
  decide +kernel

private theorem directTerm_1_0_10 :
    pilotDirectTerm 1 0 10 = directTable_1_0 10 := by
  decide +kernel

private theorem directTerm_1_0_11 :
    pilotDirectTerm 1 0 11 = directTable_1_0 11 := by
  decide +kernel

private theorem directTerm_1_0_12 :
    pilotDirectTerm 1 0 12 = directTable_1_0 12 := by
  decide +kernel

private theorem directTerm_1_0_13 :
    pilotDirectTerm 1 0 13 = directTable_1_0 13 := by
  decide +kernel

private theorem directTerm_1_0_14 :
    pilotDirectTerm 1 0 14 = directTable_1_0 14 := by
  decide +kernel

private theorem directTerm_1_0_15 :
    pilotDirectTerm 1 0 15 = directTable_1_0 15 := by
  decide +kernel

private theorem directTableSum_1_0 : (∑ s : SpinIndex, directTable_1_0 s) = 0 := by
  decide +kernel


private def directTable_1_1 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, -42, -42, 42, 42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_1_0 :
    pilotDirectTerm 1 1 0 = directTable_1_1 0 := by
  decide +kernel

private theorem directTerm_1_1_1 :
    pilotDirectTerm 1 1 1 = directTable_1_1 1 := by
  decide +kernel

private theorem directTerm_1_1_2 :
    pilotDirectTerm 1 1 2 = directTable_1_1 2 := by
  decide +kernel

private theorem directTerm_1_1_3 :
    pilotDirectTerm 1 1 3 = directTable_1_1 3 := by
  decide +kernel

private theorem directTerm_1_1_4 :
    pilotDirectTerm 1 1 4 = directTable_1_1 4 := by
  decide +kernel

private theorem directTerm_1_1_5 :
    pilotDirectTerm 1 1 5 = directTable_1_1 5 := by
  decide +kernel

private theorem directTerm_1_1_6 :
    pilotDirectTerm 1 1 6 = directTable_1_1 6 := by
  decide +kernel

private theorem directTerm_1_1_7 :
    pilotDirectTerm 1 1 7 = directTable_1_1 7 := by
  decide +kernel

private theorem directTerm_1_1_8 :
    pilotDirectTerm 1 1 8 = directTable_1_1 8 := by
  decide +kernel

private theorem directTerm_1_1_9 :
    pilotDirectTerm 1 1 9 = directTable_1_1 9 := by
  decide +kernel

private theorem directTerm_1_1_10 :
    pilotDirectTerm 1 1 10 = directTable_1_1 10 := by
  decide +kernel

private theorem directTerm_1_1_11 :
    pilotDirectTerm 1 1 11 = directTable_1_1 11 := by
  decide +kernel

private theorem directTerm_1_1_12 :
    pilotDirectTerm 1 1 12 = directTable_1_1 12 := by
  decide +kernel

private theorem directTerm_1_1_13 :
    pilotDirectTerm 1 1 13 = directTable_1_1 13 := by
  decide +kernel

private theorem directTerm_1_1_14 :
    pilotDirectTerm 1 1 14 = directTable_1_1 14 := by
  decide +kernel

private theorem directTerm_1_1_15 :
    pilotDirectTerm 1 1 15 = directTable_1_1 15 := by
  decide +kernel

private theorem directTableSum_1_1 : (∑ s : SpinIndex, directTable_1_1 s) = 0 := by
  decide +kernel


private def directTable_1_2 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 42, 42, -42, -42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_2_0 :
    pilotDirectTerm 1 2 0 = directTable_1_2 0 := by
  decide +kernel

private theorem directTerm_1_2_1 :
    pilotDirectTerm 1 2 1 = directTable_1_2 1 := by
  decide +kernel

private theorem directTerm_1_2_2 :
    pilotDirectTerm 1 2 2 = directTable_1_2 2 := by
  decide +kernel

private theorem directTerm_1_2_3 :
    pilotDirectTerm 1 2 3 = directTable_1_2 3 := by
  decide +kernel

private theorem directTerm_1_2_4 :
    pilotDirectTerm 1 2 4 = directTable_1_2 4 := by
  decide +kernel

private theorem directTerm_1_2_5 :
    pilotDirectTerm 1 2 5 = directTable_1_2 5 := by
  decide +kernel

private theorem directTerm_1_2_6 :
    pilotDirectTerm 1 2 6 = directTable_1_2 6 := by
  decide +kernel

private theorem directTerm_1_2_7 :
    pilotDirectTerm 1 2 7 = directTable_1_2 7 := by
  decide +kernel

private theorem directTerm_1_2_8 :
    pilotDirectTerm 1 2 8 = directTable_1_2 8 := by
  decide +kernel

private theorem directTerm_1_2_9 :
    pilotDirectTerm 1 2 9 = directTable_1_2 9 := by
  decide +kernel

private theorem directTerm_1_2_10 :
    pilotDirectTerm 1 2 10 = directTable_1_2 10 := by
  decide +kernel

private theorem directTerm_1_2_11 :
    pilotDirectTerm 1 2 11 = directTable_1_2 11 := by
  decide +kernel

private theorem directTerm_1_2_12 :
    pilotDirectTerm 1 2 12 = directTable_1_2 12 := by
  decide +kernel

private theorem directTerm_1_2_13 :
    pilotDirectTerm 1 2 13 = directTable_1_2 13 := by
  decide +kernel

private theorem directTerm_1_2_14 :
    pilotDirectTerm 1 2 14 = directTable_1_2 14 := by
  decide +kernel

private theorem directTerm_1_2_15 :
    pilotDirectTerm 1 2 15 = directTable_1_2 15 := by
  decide +kernel

private theorem directTableSum_1_2 : (∑ s : SpinIndex, directTable_1_2 s) = 0 := by
  decide +kernel


private def directTable_1_3 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_3_0 :
    pilotDirectTerm 1 3 0 = directTable_1_3 0 := by
  decide +kernel

private theorem directTerm_1_3_1 :
    pilotDirectTerm 1 3 1 = directTable_1_3 1 := by
  decide +kernel

private theorem directTerm_1_3_2 :
    pilotDirectTerm 1 3 2 = directTable_1_3 2 := by
  decide +kernel

private theorem directTerm_1_3_3 :
    pilotDirectTerm 1 3 3 = directTable_1_3 3 := by
  decide +kernel

private theorem directTerm_1_3_4 :
    pilotDirectTerm 1 3 4 = directTable_1_3 4 := by
  decide +kernel

private theorem directTerm_1_3_5 :
    pilotDirectTerm 1 3 5 = directTable_1_3 5 := by
  decide +kernel

private theorem directTerm_1_3_6 :
    pilotDirectTerm 1 3 6 = directTable_1_3 6 := by
  decide +kernel

private theorem directTerm_1_3_7 :
    pilotDirectTerm 1 3 7 = directTable_1_3 7 := by
  decide +kernel

private theorem directTerm_1_3_8 :
    pilotDirectTerm 1 3 8 = directTable_1_3 8 := by
  decide +kernel

private theorem directTerm_1_3_9 :
    pilotDirectTerm 1 3 9 = directTable_1_3 9 := by
  decide +kernel

private theorem directTerm_1_3_10 :
    pilotDirectTerm 1 3 10 = directTable_1_3 10 := by
  decide +kernel

private theorem directTerm_1_3_11 :
    pilotDirectTerm 1 3 11 = directTable_1_3 11 := by
  decide +kernel

private theorem directTerm_1_3_12 :
    pilotDirectTerm 1 3 12 = directTable_1_3 12 := by
  decide +kernel

private theorem directTerm_1_3_13 :
    pilotDirectTerm 1 3 13 = directTable_1_3 13 := by
  decide +kernel

private theorem directTerm_1_3_14 :
    pilotDirectTerm 1 3 14 = directTable_1_3 14 := by
  decide +kernel

private theorem directTerm_1_3_15 :
    pilotDirectTerm 1 3 15 = directTable_1_3 15 := by
  decide +kernel

private theorem directTableSum_1_3 : (∑ s : SpinIndex, directTable_1_3 s) = 0 := by
  decide +kernel


private def directTable_2_0 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_0_0 :
    pilotDirectTerm 2 0 0 = directTable_2_0 0 := by
  decide +kernel

private theorem directTerm_2_0_1 :
    pilotDirectTerm 2 0 1 = directTable_2_0 1 := by
  decide +kernel

private theorem directTerm_2_0_2 :
    pilotDirectTerm 2 0 2 = directTable_2_0 2 := by
  decide +kernel

private theorem directTerm_2_0_3 :
    pilotDirectTerm 2 0 3 = directTable_2_0 3 := by
  decide +kernel

private theorem directTerm_2_0_4 :
    pilotDirectTerm 2 0 4 = directTable_2_0 4 := by
  decide +kernel

private theorem directTerm_2_0_5 :
    pilotDirectTerm 2 0 5 = directTable_2_0 5 := by
  decide +kernel

private theorem directTerm_2_0_6 :
    pilotDirectTerm 2 0 6 = directTable_2_0 6 := by
  decide +kernel

private theorem directTerm_2_0_7 :
    pilotDirectTerm 2 0 7 = directTable_2_0 7 := by
  decide +kernel

private theorem directTerm_2_0_8 :
    pilotDirectTerm 2 0 8 = directTable_2_0 8 := by
  decide +kernel

private theorem directTerm_2_0_9 :
    pilotDirectTerm 2 0 9 = directTable_2_0 9 := by
  decide +kernel

private theorem directTerm_2_0_10 :
    pilotDirectTerm 2 0 10 = directTable_2_0 10 := by
  decide +kernel

private theorem directTerm_2_0_11 :
    pilotDirectTerm 2 0 11 = directTable_2_0 11 := by
  decide +kernel

private theorem directTerm_2_0_12 :
    pilotDirectTerm 2 0 12 = directTable_2_0 12 := by
  decide +kernel

private theorem directTerm_2_0_13 :
    pilotDirectTerm 2 0 13 = directTable_2_0 13 := by
  decide +kernel

private theorem directTerm_2_0_14 :
    pilotDirectTerm 2 0 14 = directTable_2_0 14 := by
  decide +kernel

private theorem directTerm_2_0_15 :
    pilotDirectTerm 2 0 15 = directTable_2_0 15 := by
  decide +kernel

private theorem directTableSum_2_0 : (∑ s : SpinIndex, directTable_2_0 s) = 0 := by
  decide +kernel


private def directTable_2_1 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 42, 42, -42, -42, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_1_0 :
    pilotDirectTerm 2 1 0 = directTable_2_1 0 := by
  decide +kernel

private theorem directTerm_2_1_1 :
    pilotDirectTerm 2 1 1 = directTable_2_1 1 := by
  decide +kernel

private theorem directTerm_2_1_2 :
    pilotDirectTerm 2 1 2 = directTable_2_1 2 := by
  decide +kernel

private theorem directTerm_2_1_3 :
    pilotDirectTerm 2 1 3 = directTable_2_1 3 := by
  decide +kernel

private theorem directTerm_2_1_4 :
    pilotDirectTerm 2 1 4 = directTable_2_1 4 := by
  decide +kernel

private theorem directTerm_2_1_5 :
    pilotDirectTerm 2 1 5 = directTable_2_1 5 := by
  decide +kernel

private theorem directTerm_2_1_6 :
    pilotDirectTerm 2 1 6 = directTable_2_1 6 := by
  decide +kernel

private theorem directTerm_2_1_7 :
    pilotDirectTerm 2 1 7 = directTable_2_1 7 := by
  decide +kernel

private theorem directTerm_2_1_8 :
    pilotDirectTerm 2 1 8 = directTable_2_1 8 := by
  decide +kernel

private theorem directTerm_2_1_9 :
    pilotDirectTerm 2 1 9 = directTable_2_1 9 := by
  decide +kernel

private theorem directTerm_2_1_10 :
    pilotDirectTerm 2 1 10 = directTable_2_1 10 := by
  decide +kernel

private theorem directTerm_2_1_11 :
    pilotDirectTerm 2 1 11 = directTable_2_1 11 := by
  decide +kernel

private theorem directTerm_2_1_12 :
    pilotDirectTerm 2 1 12 = directTable_2_1 12 := by
  decide +kernel

private theorem directTerm_2_1_13 :
    pilotDirectTerm 2 1 13 = directTable_2_1 13 := by
  decide +kernel

private theorem directTerm_2_1_14 :
    pilotDirectTerm 2 1 14 = directTable_2_1 14 := by
  decide +kernel

private theorem directTerm_2_1_15 :
    pilotDirectTerm 2 1 15 = directTable_2_1 15 := by
  decide +kernel

private theorem directTableSum_2_1 : (∑ s : SpinIndex, directTable_2_1 s) = 0 := by
  decide +kernel


private def directTable_2_2 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, -42, -42, 42, 42, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_2_0 :
    pilotDirectTerm 2 2 0 = directTable_2_2 0 := by
  decide +kernel

private theorem directTerm_2_2_1 :
    pilotDirectTerm 2 2 1 = directTable_2_2 1 := by
  decide +kernel

private theorem directTerm_2_2_2 :
    pilotDirectTerm 2 2 2 = directTable_2_2 2 := by
  decide +kernel

private theorem directTerm_2_2_3 :
    pilotDirectTerm 2 2 3 = directTable_2_2 3 := by
  decide +kernel

private theorem directTerm_2_2_4 :
    pilotDirectTerm 2 2 4 = directTable_2_2 4 := by
  decide +kernel

private theorem directTerm_2_2_5 :
    pilotDirectTerm 2 2 5 = directTable_2_2 5 := by
  decide +kernel

private theorem directTerm_2_2_6 :
    pilotDirectTerm 2 2 6 = directTable_2_2 6 := by
  decide +kernel

private theorem directTerm_2_2_7 :
    pilotDirectTerm 2 2 7 = directTable_2_2 7 := by
  decide +kernel

private theorem directTerm_2_2_8 :
    pilotDirectTerm 2 2 8 = directTable_2_2 8 := by
  decide +kernel

private theorem directTerm_2_2_9 :
    pilotDirectTerm 2 2 9 = directTable_2_2 9 := by
  decide +kernel

private theorem directTerm_2_2_10 :
    pilotDirectTerm 2 2 10 = directTable_2_2 10 := by
  decide +kernel

private theorem directTerm_2_2_11 :
    pilotDirectTerm 2 2 11 = directTable_2_2 11 := by
  decide +kernel

private theorem directTerm_2_2_12 :
    pilotDirectTerm 2 2 12 = directTable_2_2 12 := by
  decide +kernel

private theorem directTerm_2_2_13 :
    pilotDirectTerm 2 2 13 = directTable_2_2 13 := by
  decide +kernel

private theorem directTerm_2_2_14 :
    pilotDirectTerm 2 2 14 = directTable_2_2 14 := by
  decide +kernel

private theorem directTerm_2_2_15 :
    pilotDirectTerm 2 2 15 = directTable_2_2 15 := by
  decide +kernel

private theorem directTableSum_2_2 : (∑ s : SpinIndex, directTable_2_2 s) = 0 := by
  decide +kernel


private def directTable_2_3 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_3_0 :
    pilotDirectTerm 2 3 0 = directTable_2_3 0 := by
  decide +kernel

private theorem directTerm_2_3_1 :
    pilotDirectTerm 2 3 1 = directTable_2_3 1 := by
  decide +kernel

private theorem directTerm_2_3_2 :
    pilotDirectTerm 2 3 2 = directTable_2_3 2 := by
  decide +kernel

private theorem directTerm_2_3_3 :
    pilotDirectTerm 2 3 3 = directTable_2_3 3 := by
  decide +kernel

private theorem directTerm_2_3_4 :
    pilotDirectTerm 2 3 4 = directTable_2_3 4 := by
  decide +kernel

private theorem directTerm_2_3_5 :
    pilotDirectTerm 2 3 5 = directTable_2_3 5 := by
  decide +kernel

private theorem directTerm_2_3_6 :
    pilotDirectTerm 2 3 6 = directTable_2_3 6 := by
  decide +kernel

private theorem directTerm_2_3_7 :
    pilotDirectTerm 2 3 7 = directTable_2_3 7 := by
  decide +kernel

private theorem directTerm_2_3_8 :
    pilotDirectTerm 2 3 8 = directTable_2_3 8 := by
  decide +kernel

private theorem directTerm_2_3_9 :
    pilotDirectTerm 2 3 9 = directTable_2_3 9 := by
  decide +kernel

private theorem directTerm_2_3_10 :
    pilotDirectTerm 2 3 10 = directTable_2_3 10 := by
  decide +kernel

private theorem directTerm_2_3_11 :
    pilotDirectTerm 2 3 11 = directTable_2_3 11 := by
  decide +kernel

private theorem directTerm_2_3_12 :
    pilotDirectTerm 2 3 12 = directTable_2_3 12 := by
  decide +kernel

private theorem directTerm_2_3_13 :
    pilotDirectTerm 2 3 13 = directTable_2_3 13 := by
  decide +kernel

private theorem directTerm_2_3_14 :
    pilotDirectTerm 2 3 14 = directTable_2_3 14 := by
  decide +kernel

private theorem directTerm_2_3_15 :
    pilotDirectTerm 2 3 15 = directTable_2_3 15 := by
  decide +kernel

private theorem directTableSum_2_3 : (∑ s : SpinIndex, directTable_2_3 s) = 0 := by
  decide +kernel

section

attribute [local irreducible] pilotDirectTerm seedCoefficient pilotColorA pilotColorB
  pilotColorMask colorByteResidual

private theorem directRow_0_0 (s : SpinIndex) :
    pilotDirectTerm 0 0 s = directTable_0_0 s := by
  fin_cases s
  · exact directTerm_0_0_0
  · exact directTerm_0_0_1
  · exact directTerm_0_0_2
  · exact directTerm_0_0_3
  · exact directTerm_0_0_4
  · exact directTerm_0_0_5
  · exact directTerm_0_0_6
  · exact directTerm_0_0_7
  · exact directTerm_0_0_8
  · exact directTerm_0_0_9
  · exact directTerm_0_0_10
  · exact directTerm_0_0_11
  · exact directTerm_0_0_12
  · exact directTerm_0_0_13
  · exact directTerm_0_0_14
  · exact directTerm_0_0_15

private theorem directSum_0_0 : (∑ s : SpinIndex, pilotDirectTerm 0 0 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_0_0 s :=
      Finset.sum_congr rfl (fun s _ => directRow_0_0 s)
    _ = 0 := directTableSum_0_0

private theorem directRow_0_1 (s : SpinIndex) :
    pilotDirectTerm 0 1 s = directTable_0_1 s := by
  fin_cases s
  · exact directTerm_0_1_0
  · exact directTerm_0_1_1
  · exact directTerm_0_1_2
  · exact directTerm_0_1_3
  · exact directTerm_0_1_4
  · exact directTerm_0_1_5
  · exact directTerm_0_1_6
  · exact directTerm_0_1_7
  · exact directTerm_0_1_8
  · exact directTerm_0_1_9
  · exact directTerm_0_1_10
  · exact directTerm_0_1_11
  · exact directTerm_0_1_12
  · exact directTerm_0_1_13
  · exact directTerm_0_1_14
  · exact directTerm_0_1_15

private theorem directSum_0_1 : (∑ s : SpinIndex, pilotDirectTerm 0 1 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_0_1 s :=
      Finset.sum_congr rfl (fun s _ => directRow_0_1 s)
    _ = 0 := directTableSum_0_1

private theorem directRow_0_2 (s : SpinIndex) :
    pilotDirectTerm 0 2 s = directTable_0_2 s := by
  fin_cases s
  · exact directTerm_0_2_0
  · exact directTerm_0_2_1
  · exact directTerm_0_2_2
  · exact directTerm_0_2_3
  · exact directTerm_0_2_4
  · exact directTerm_0_2_5
  · exact directTerm_0_2_6
  · exact directTerm_0_2_7
  · exact directTerm_0_2_8
  · exact directTerm_0_2_9
  · exact directTerm_0_2_10
  · exact directTerm_0_2_11
  · exact directTerm_0_2_12
  · exact directTerm_0_2_13
  · exact directTerm_0_2_14
  · exact directTerm_0_2_15

private theorem directSum_0_2 : (∑ s : SpinIndex, pilotDirectTerm 0 2 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_0_2 s :=
      Finset.sum_congr rfl (fun s _ => directRow_0_2 s)
    _ = 0 := directTableSum_0_2

private theorem directRow_0_3 (s : SpinIndex) :
    pilotDirectTerm 0 3 s = directTable_0_3 s := by
  fin_cases s
  · exact directTerm_0_3_0
  · exact directTerm_0_3_1
  · exact directTerm_0_3_2
  · exact directTerm_0_3_3
  · exact directTerm_0_3_4
  · exact directTerm_0_3_5
  · exact directTerm_0_3_6
  · exact directTerm_0_3_7
  · exact directTerm_0_3_8
  · exact directTerm_0_3_9
  · exact directTerm_0_3_10
  · exact directTerm_0_3_11
  · exact directTerm_0_3_12
  · exact directTerm_0_3_13
  · exact directTerm_0_3_14
  · exact directTerm_0_3_15

private theorem directSum_0_3 : (∑ s : SpinIndex, pilotDirectTerm 0 3 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_0_3 s :=
      Finset.sum_congr rfl (fun s _ => directRow_0_3 s)
    _ = 0 := directTableSum_0_3

private theorem directRow_1_0 (s : SpinIndex) :
    pilotDirectTerm 1 0 s = directTable_1_0 s := by
  fin_cases s
  · exact directTerm_1_0_0
  · exact directTerm_1_0_1
  · exact directTerm_1_0_2
  · exact directTerm_1_0_3
  · exact directTerm_1_0_4
  · exact directTerm_1_0_5
  · exact directTerm_1_0_6
  · exact directTerm_1_0_7
  · exact directTerm_1_0_8
  · exact directTerm_1_0_9
  · exact directTerm_1_0_10
  · exact directTerm_1_0_11
  · exact directTerm_1_0_12
  · exact directTerm_1_0_13
  · exact directTerm_1_0_14
  · exact directTerm_1_0_15

private theorem directSum_1_0 : (∑ s : SpinIndex, pilotDirectTerm 1 0 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_1_0 s :=
      Finset.sum_congr rfl (fun s _ => directRow_1_0 s)
    _ = 0 := directTableSum_1_0

private theorem directRow_1_1 (s : SpinIndex) :
    pilotDirectTerm 1 1 s = directTable_1_1 s := by
  fin_cases s
  · exact directTerm_1_1_0
  · exact directTerm_1_1_1
  · exact directTerm_1_1_2
  · exact directTerm_1_1_3
  · exact directTerm_1_1_4
  · exact directTerm_1_1_5
  · exact directTerm_1_1_6
  · exact directTerm_1_1_7
  · exact directTerm_1_1_8
  · exact directTerm_1_1_9
  · exact directTerm_1_1_10
  · exact directTerm_1_1_11
  · exact directTerm_1_1_12
  · exact directTerm_1_1_13
  · exact directTerm_1_1_14
  · exact directTerm_1_1_15

private theorem directSum_1_1 : (∑ s : SpinIndex, pilotDirectTerm 1 1 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_1_1 s :=
      Finset.sum_congr rfl (fun s _ => directRow_1_1 s)
    _ = 0 := directTableSum_1_1

private theorem directRow_1_2 (s : SpinIndex) :
    pilotDirectTerm 1 2 s = directTable_1_2 s := by
  fin_cases s
  · exact directTerm_1_2_0
  · exact directTerm_1_2_1
  · exact directTerm_1_2_2
  · exact directTerm_1_2_3
  · exact directTerm_1_2_4
  · exact directTerm_1_2_5
  · exact directTerm_1_2_6
  · exact directTerm_1_2_7
  · exact directTerm_1_2_8
  · exact directTerm_1_2_9
  · exact directTerm_1_2_10
  · exact directTerm_1_2_11
  · exact directTerm_1_2_12
  · exact directTerm_1_2_13
  · exact directTerm_1_2_14
  · exact directTerm_1_2_15

private theorem directSum_1_2 : (∑ s : SpinIndex, pilotDirectTerm 1 2 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_1_2 s :=
      Finset.sum_congr rfl (fun s _ => directRow_1_2 s)
    _ = 0 := directTableSum_1_2

private theorem directRow_1_3 (s : SpinIndex) :
    pilotDirectTerm 1 3 s = directTable_1_3 s := by
  fin_cases s
  · exact directTerm_1_3_0
  · exact directTerm_1_3_1
  · exact directTerm_1_3_2
  · exact directTerm_1_3_3
  · exact directTerm_1_3_4
  · exact directTerm_1_3_5
  · exact directTerm_1_3_6
  · exact directTerm_1_3_7
  · exact directTerm_1_3_8
  · exact directTerm_1_3_9
  · exact directTerm_1_3_10
  · exact directTerm_1_3_11
  · exact directTerm_1_3_12
  · exact directTerm_1_3_13
  · exact directTerm_1_3_14
  · exact directTerm_1_3_15

private theorem directSum_1_3 : (∑ s : SpinIndex, pilotDirectTerm 1 3 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_1_3 s :=
      Finset.sum_congr rfl (fun s _ => directRow_1_3 s)
    _ = 0 := directTableSum_1_3

private theorem directRow_2_0 (s : SpinIndex) :
    pilotDirectTerm 2 0 s = directTable_2_0 s := by
  fin_cases s
  · exact directTerm_2_0_0
  · exact directTerm_2_0_1
  · exact directTerm_2_0_2
  · exact directTerm_2_0_3
  · exact directTerm_2_0_4
  · exact directTerm_2_0_5
  · exact directTerm_2_0_6
  · exact directTerm_2_0_7
  · exact directTerm_2_0_8
  · exact directTerm_2_0_9
  · exact directTerm_2_0_10
  · exact directTerm_2_0_11
  · exact directTerm_2_0_12
  · exact directTerm_2_0_13
  · exact directTerm_2_0_14
  · exact directTerm_2_0_15

private theorem directSum_2_0 : (∑ s : SpinIndex, pilotDirectTerm 2 0 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_2_0 s :=
      Finset.sum_congr rfl (fun s _ => directRow_2_0 s)
    _ = 0 := directTableSum_2_0

private theorem directRow_2_1 (s : SpinIndex) :
    pilotDirectTerm 2 1 s = directTable_2_1 s := by
  fin_cases s
  · exact directTerm_2_1_0
  · exact directTerm_2_1_1
  · exact directTerm_2_1_2
  · exact directTerm_2_1_3
  · exact directTerm_2_1_4
  · exact directTerm_2_1_5
  · exact directTerm_2_1_6
  · exact directTerm_2_1_7
  · exact directTerm_2_1_8
  · exact directTerm_2_1_9
  · exact directTerm_2_1_10
  · exact directTerm_2_1_11
  · exact directTerm_2_1_12
  · exact directTerm_2_1_13
  · exact directTerm_2_1_14
  · exact directTerm_2_1_15

private theorem directSum_2_1 : (∑ s : SpinIndex, pilotDirectTerm 2 1 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_2_1 s :=
      Finset.sum_congr rfl (fun s _ => directRow_2_1 s)
    _ = 0 := directTableSum_2_1

private theorem directRow_2_2 (s : SpinIndex) :
    pilotDirectTerm 2 2 s = directTable_2_2 s := by
  fin_cases s
  · exact directTerm_2_2_0
  · exact directTerm_2_2_1
  · exact directTerm_2_2_2
  · exact directTerm_2_2_3
  · exact directTerm_2_2_4
  · exact directTerm_2_2_5
  · exact directTerm_2_2_6
  · exact directTerm_2_2_7
  · exact directTerm_2_2_8
  · exact directTerm_2_2_9
  · exact directTerm_2_2_10
  · exact directTerm_2_2_11
  · exact directTerm_2_2_12
  · exact directTerm_2_2_13
  · exact directTerm_2_2_14
  · exact directTerm_2_2_15

private theorem directSum_2_2 : (∑ s : SpinIndex, pilotDirectTerm 2 2 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_2_2 s :=
      Finset.sum_congr rfl (fun s _ => directRow_2_2 s)
    _ = 0 := directTableSum_2_2

private theorem directRow_2_3 (s : SpinIndex) :
    pilotDirectTerm 2 3 s = directTable_2_3 s := by
  fin_cases s
  · exact directTerm_2_3_0
  · exact directTerm_2_3_1
  · exact directTerm_2_3_2
  · exact directTerm_2_3_3
  · exact directTerm_2_3_4
  · exact directTerm_2_3_5
  · exact directTerm_2_3_6
  · exact directTerm_2_3_7
  · exact directTerm_2_3_8
  · exact directTerm_2_3_9
  · exact directTerm_2_3_10
  · exact directTerm_2_3_11
  · exact directTerm_2_3_12
  · exact directTerm_2_3_13
  · exact directTerm_2_3_14
  · exact directTerm_2_3_15

private theorem directSum_2_3 : (∑ s : SpinIndex, pilotDirectTerm 2 3 s) = 0 := by
  calc
    _ = ∑ s : SpinIndex, directTable_2_3 s :=
      Finset.sum_congr rfl (fun s _ => directRow_2_3 s)
    _ = 0 := directTableSum_2_3

theorem pilot_direct_byte_zero (p : Fin 3) (m : Fin 4) :
    colorByteResidual (fun j => seedCoefficient j.val) (pilotColorA p) (pilotColorB p)
      (pilotColorMask p m) = 0 := by
  rw [pilot_direct_eq_sum]
  fin_cases p
  · fin_cases m
    · exact directSum_0_0
    · exact directSum_0_1
    · exact directSum_0_2
    · exact directSum_0_3
  · fin_cases m
    · exact directSum_1_0
    · exact directSum_1_1
    · exact directSum_1_2
    · exact directSum_1_3
  · fin_cases m
    · exact directSum_2_0
    · exact directSum_2_1
    · exact directSum_2_2
    · exact directSum_2_3

end

#print axioms pilot_direct_byte_zero

attribute [local irreducible] seedCoefficient pilotColorA pilotColorB pilotColorMask
  pilotExteriorSign templateResidual colorByteResidual colorIntegerResidual

private theorem packed_color_zero_of_byte_zero (f : Occupation → ℤ)
    (a b : ColorIndex 2) (m : Occupation) (h : colorByteResidual f a b m = 0) :
    packedColorPlane a b (integerPacked f) m = 0 := by
  calc
    _ = (colorIntegerResidual f a b m : ℂ) :=
      packedColorPlane_integer_at f a b m
    _ = (colorByteResidual f a b m : ℂ) :=
      congrArg (fun z : ℤ => (z : ℂ)) (colorByteResidual_eq f a b m).symm
    _ = (0 : ℂ) := by
      rw [h, Int.cast_zero]

theorem pilot_original_packed_color_zero (p : Fin 3) (m : Fin 4) :
    packedColorPlane (pilotColorA p) (pilotColorB p)
      (integerPacked (fun j => seedCoefficient j.val)) (pilotColorMask p m) = 0 :=
  packed_color_zero_of_byte_zero (fun j => seedCoefficient j.val)
    (pilotColorA p) (pilotColorB p) (pilotColorMask p m) (pilot_direct_byte_zero p m)

#print axioms pilot_original_packed_color_zero

theorem pilot_direct_matches_template (p : Fin 3) (m : Fin 4) :
    colorByteResidual (fun j => seedCoefficient j.val) (pilotColorA p) (pilotColorB p)
      (pilotColorMask p m) =
      2 * pilotExteriorSign p m *
        templateResidual (k := 2)
          (fun j => pilotExteriorSign p j * seedCoefficient (pilotColorMask p j).val) m := by
  calc
    _ = 0 := pilot_direct_byte_zero p m
    _ = 2 * pilotExteriorSign p m * 0 := (mul_zero _).symm
    _ = _ := congrArg (fun z : ℤ => 2 * pilotExteriorSign p m * z)
      (pilot_seed_local_residual p m).symm

#print axioms pilot_direct_matches_template

end
end FCP.BFSSFixed52Independent
