import diagnostics.BFSSFixed52ColorTemplatePilotAudit

/-! Direct comparison on exactly the same frozen masks as the template pilot. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor
open FCP.BFSSMSYPackedMask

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

/- Cache each frozen predecessor coefficient once, with its own kernel proof.
   The direct calculation remains independent of the compressed template. -/
private def pilotDirectPred (p : Fin 3) (m : Fin 4) (s : SpinIndex) : ℕ :=
  let a := arithmeticLabel s (pilotColorA p)
  let b := arithmeticLabel s (pilotColorB p)
  (xorMask (n := 24) (xorMask (n := 24) (pilotColorMask p m) a.1) b.1).val

private def pilotDirectWeight (p : Fin 3) (m : Fin 4) (s : SpinIndex) : ℤ :=
  let a := arithmeticLabel s (pilotColorA p)
  let b := arithmeticLabel s (pilotColorB p)
  let mid := xorMask (n := 24) (pilotColorMask p m) a.1
  let prev := xorMask (n := 24) mid b.1
  colorPhaseSign s * byteSign prev (b.1.val + b.2.val) *
    byteSign mid (a.1.val + a.2.val)

section
attribute [local irreducible] seedCoefficient arithmeticLabel byteSign colorPhaseSign
  pilotColorA pilotColorB pilotColorMask

private theorem pilotDirectTerm_factor (p : Fin 3) (m : Fin 4) (s : SpinIndex) :
    pilotDirectTerm p m s =
      seedCoefficient (pilotDirectPred p m s) * pilotDirectWeight p m s := by
  simp only [pilotDirectTerm, colorPairByte, pilotDirectPred, pilotDirectWeight]
  ring

end

private theorem directSeed_38016 : seedCoefficient 38016 = (-42) := by
  decide +kernel

private theorem directSeed_38022 : seedCoefficient 38022 = 0 := by
  decide +kernel

private theorem directSeed_38064 : seedCoefficient 38064 = 0 := by
  decide +kernel

private theorem directSeed_38144 : seedCoefficient 38144 = 0 := by
  decide +kernel

private theorem directSeed_38150 : seedCoefficient 38150 = 0 := by
  decide +kernel

private theorem directSeed_38192 : seedCoefficient 38192 = 0 := by
  decide +kernel

private theorem directSeed_39040 : seedCoefficient 39040 = 0 := by
  decide +kernel

private theorem directSeed_39046 : seedCoefficient 39046 = 0 := by
  decide +kernel

private theorem directSeed_39088 : seedCoefficient 39088 = 0 := by
  decide +kernel

private theorem directSeed_39168 : seedCoefficient 39168 = (-42) := by
  decide +kernel

private theorem directSeed_39171 : seedCoefficient 39171 = 0 := by
  decide +kernel

private theorem directSeed_39174 : seedCoefficient 39174 = 0 := by
  decide +kernel

private theorem directSeed_39192 : seedCoefficient 39192 = 0 := by
  decide +kernel

private theorem directSeed_39216 : seedCoefficient 39216 = 0 := by
  decide +kernel

private theorem directSeed_39360 : seedCoefficient 39360 = 0 := by
  decide +kernel

private theorem directSeed_40704 : seedCoefficient 40704 = 0 := by
  decide +kernel

private theorem directSeed_43264 : seedCoefficient 43264 = 0 := by
  decide +kernel

private theorem directSeed_43267 : seedCoefficient 43267 = 0 := by
  decide +kernel

private theorem directSeed_43288 : seedCoefficient 43288 = 0 := by
  decide +kernel

private theorem directSeed_43456 : seedCoefficient 43456 = 0 := by
  decide +kernel

private theorem directSeed_44800 : seedCoefficient 44800 = 0 := by
  decide +kernel

private theorem directSeed_62592 : seedCoefficient 62592 = 0 := by
  decide +kernel

private theorem directSeed_62720 : seedCoefficient 62720 = 0 := by
  decide +kernel

private theorem directSeed_63616 : seedCoefficient 63616 = 0 := by
  decide +kernel

private theorem directSeed_63744 : seedCoefficient 63744 = 0 := by
  decide +kernel

private theorem directSeed_71936 : seedCoefficient 71936 = 0 := by
  decide +kernel

private theorem directSeed_71939 : seedCoefficient 71939 = 0 := by
  decide +kernel

private theorem directSeed_71960 : seedCoefficient 71960 = 0 := by
  decide +kernel

private theorem directSeed_72128 : seedCoefficient 72128 = 0 := by
  decide +kernel

private theorem directSeed_73472 : seedCoefficient 73472 = 0 := by
  decide +kernel

private theorem directSeed_76032 : seedCoefficient 76032 = (-42) := by
  decide +kernel

private theorem directSeed_76035 : seedCoefficient 76035 = 0 := by
  decide +kernel

private theorem directSeed_76056 : seedCoefficient 76056 = 0 := by
  decide +kernel

private theorem directSeed_76224 : seedCoefficient 76224 = 0 := by
  decide +kernel

private theorem directSeed_77568 : seedCoefficient 77568 = 0 := by
  decide +kernel

private theorem directSeed_110912 : seedCoefficient 110912 = 0 := by
  decide +kernel

private theorem directSeed_113152 : seedCoefficient 113152 = 0 := by
  decide +kernel

private theorem directSeed_113472 : seedCoefficient 113472 = (-42) := by
  decide +kernel

private theorem directSeed_113477 : seedCoefficient 113477 = 0 := by
  decide +kernel

private theorem directSeed_113512 : seedCoefficient 113512 = 0 := by
  decide +kernel

private theorem directSeed_123200 : seedCoefficient 123200 = 0 := by
  decide +kernel

private theorem directSeed_125440 : seedCoefficient 125440 = 0 := by
  decide +kernel

private theorem directSeed_125760 : seedCoefficient 125760 = 0 := by
  decide +kernel

private theorem directSeed_125765 : seedCoefficient 125765 = 0 := by
  decide +kernel

private theorem directSeed_125800 : seedCoefficient 125800 = 0 := by
  decide +kernel

private theorem directSeed_209216 : seedCoefficient 209216 = 0 := by
  decide +kernel

private theorem directSeed_211456 : seedCoefficient 211456 = 0 := by
  decide +kernel

private theorem directSeed_211776 : seedCoefficient 211776 = 0 := by
  decide +kernel

private theorem directSeed_211781 : seedCoefficient 211781 = 0 := by
  decide +kernel

private theorem directSeed_211816 : seedCoefficient 211816 = 0 := by
  decide +kernel

private theorem directSeed_221504 : seedCoefficient 221504 = 0 := by
  decide +kernel

private theorem directSeed_223744 : seedCoefficient 223744 = 0 := by
  decide +kernel

private theorem directSeed_224064 : seedCoefficient 224064 = (-42) := by
  decide +kernel

private theorem directSeed_224069 : seedCoefficient 224069 = 0 := by
  decide +kernel

private theorem directSeed_224104 : seedCoefficient 224104 = 0 := by
  decide +kernel

private theorem directSeed_234624 : seedCoefficient 234624 = 0 := by
  decide +kernel

private theorem directSeed_234752 : seedCoefficient 234752 = 0 := by
  decide +kernel

private theorem directSeed_235648 : seedCoefficient 235648 = 0 := by
  decide +kernel

private theorem directSeed_235776 : seedCoefficient 235776 = 0 := by
  decide +kernel

private theorem directSeed_825600 : seedCoefficient 825600 = 0 := by
  decide +kernel

private theorem directSeed_829696 : seedCoefficient 829696 = 0 := by
  decide +kernel

private theorem directSeed_858368 : seedCoefficient 858368 = 0 := by
  decide +kernel

private theorem directSeed_862464 : seedCoefficient 862464 = 0 := by
  decide +kernel

private theorem directSeed_1424192 : seedCoefficient 1424192 = 0 := by
  decide +kernel

private theorem directSeed_1436480 : seedCoefficient 1436480 = 0 := by
  decide +kernel

private theorem directSeed_1522496 : seedCoefficient 1522496 = 0 := by
  decide +kernel

private theorem directSeed_1534784 : seedCoefficient 1534784 = 0 := by
  decide +kernel

private theorem directSeed_1610880 : seedCoefficient 1610880 = 0 := by
  decide +kernel

private theorem directSeed_1611008 : seedCoefficient 1611008 = 0 := by
  decide +kernel

private theorem directSeed_1611904 : seedCoefficient 1611904 = 0 := by
  decide +kernel

private theorem directSeed_1612032 : seedCoefficient 1612032 = 0 := by
  decide +kernel

private theorem directSeed_6330624 : seedCoefficient 6330624 = 0 := by
  decide +kernel

private theorem directSeed_6334720 : seedCoefficient 6334720 = 0 := by
  decide +kernel

private theorem directSeed_6363392 : seedCoefficient 6363392 = 0 := by
  decide +kernel

private theorem directSeed_6367488 : seedCoefficient 6367488 = 0 := by
  decide +kernel

private theorem directSeed_10599232 : seedCoefficient 10599232 = 0 := by
  decide +kernel

private theorem directSeed_10611520 : seedCoefficient 10611520 = 0 := by
  decide +kernel

private theorem directSeed_10697536 : seedCoefficient 10697536 = 0 := by
  decide +kernel

private theorem directSeed_10709824 : seedCoefficient 10709824 = 0 := by
  decide +kernel

private theorem directSeed_12620928 : seedCoefficient 12620928 = 0 := by
  decide +kernel

private theorem directSeed_12621056 : seedCoefficient 12621056 = 0 := by
  decide +kernel

private theorem directSeed_12621952 : seedCoefficient 12621952 = 0 := by
  decide +kernel

private theorem directSeed_12622080 : seedCoefficient 12622080 = 0 := by
  decide +kernel

section

attribute [local irreducible] pilotDirectTerm seedCoefficient

private theorem directTerm_from_factors (p : Fin 3) (m : Fin 4) (s : SpinIndex)
    (n : ℕ) (c w t : ℤ)
    (hn : pilotDirectPred p m s = n) (hc : seedCoefficient n = c)
    (hw : pilotDirectWeight p m s = w) (ht : c * w = t) :
    pilotDirectTerm p m s = t := by
  rw [pilotDirectTerm_factor, hn, hc, hw, ht]

private def directTable_0_0 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_0_0 :
    pilotDirectTerm 0 0 0 = directTable_0_0 0 :=
  directTerm_from_factors 0 0 0 39171 0 (-1) (directTable_0_0 0)
    (by decide +kernel) directSeed_39171 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_1 :
    pilotDirectTerm 0 0 1 = directTable_0_0 1 :=
  directTerm_from_factors 0 0 1 39171 0 1 (directTable_0_0 1)
    (by decide +kernel) directSeed_39171 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_2 :
    pilotDirectTerm 0 0 2 = directTable_0_0 2 :=
  directTerm_from_factors 0 0 2 39192 0 (-1) (directTable_0_0 2)
    (by decide +kernel) directSeed_39192 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_3 :
    pilotDirectTerm 0 0 3 = directTable_0_0 3 :=
  directTerm_from_factors 0 0 3 39192 0 1 (directTable_0_0 3)
    (by decide +kernel) directSeed_39192 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_4 :
    pilotDirectTerm 0 0 4 = directTable_0_0 4 :=
  directTerm_from_factors 0 0 4 39360 0 (-1) (directTable_0_0 4)
    (by decide +kernel) directSeed_39360 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_5 :
    pilotDirectTerm 0 0 5 = directTable_0_0 5 :=
  directTerm_from_factors 0 0 5 39360 0 1 (directTable_0_0 5)
    (by decide +kernel) directSeed_39360 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_6 :
    pilotDirectTerm 0 0 6 = directTable_0_0 6 :=
  directTerm_from_factors 0 0 6 40704 0 (-1) (directTable_0_0 6)
    (by decide +kernel) directSeed_40704 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_7 :
    pilotDirectTerm 0 0 7 = directTable_0_0 7 :=
  directTerm_from_factors 0 0 7 40704 0 1 (directTable_0_0 7)
    (by decide +kernel) directSeed_40704 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_8 :
    pilotDirectTerm 0 0 8 = directTable_0_0 8 :=
  directTerm_from_factors 0 0 8 43264 0 1 (directTable_0_0 8)
    (by decide +kernel) directSeed_43264 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_9 :
    pilotDirectTerm 0 0 9 = directTable_0_0 9 :=
  directTerm_from_factors 0 0 9 43264 0 1 (directTable_0_0 9)
    (by decide +kernel) directSeed_43264 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_10 :
    pilotDirectTerm 0 0 10 = directTable_0_0 10 :=
  directTerm_from_factors 0 0 10 71936 0 1 (directTable_0_0 10)
    (by decide +kernel) directSeed_71936 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_11 :
    pilotDirectTerm 0 0 11 = directTable_0_0 11 :=
  directTerm_from_factors 0 0 11 71936 0 1 (directTable_0_0 11)
    (by decide +kernel) directSeed_71936 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_12 :
    pilotDirectTerm 0 0 12 = directTable_0_0 12 :=
  directTerm_from_factors 0 0 12 825600 0 (-1) (directTable_0_0 12)
    (by decide +kernel) directSeed_825600 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_13 :
    pilotDirectTerm 0 0 13 = directTable_0_0 13 :=
  directTerm_from_factors 0 0 13 825600 0 1 (directTable_0_0 13)
    (by decide +kernel) directSeed_825600 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_14 :
    pilotDirectTerm 0 0 14 = directTable_0_0 14 :=
  directTerm_from_factors 0 0 14 6330624 0 (-1) (directTable_0_0 14)
    (by decide +kernel) directSeed_6330624 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_0_15 :
    pilotDirectTerm 0 0 15 = directTable_0_0 15 :=
  directTerm_from_factors 0 0 15 6330624 0 1 (directTable_0_0 15)
    (by decide +kernel) directSeed_6330624 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_0_0 : (∑ s : SpinIndex, directTable_0_0 s) = 0 := by
  decide +kernel

private def directTable_0_1 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 42, 42, -42, -42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_1_0 :
    pilotDirectTerm 0 1 0 = directTable_0_1 0 :=
  directTerm_from_factors 0 1 0 43267 0 (-1) (directTable_0_1 0)
    (by decide +kernel) directSeed_43267 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_1 :
    pilotDirectTerm 0 1 1 = directTable_0_1 1 :=
  directTerm_from_factors 0 1 1 43267 0 1 (directTable_0_1 1)
    (by decide +kernel) directSeed_43267 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_2 :
    pilotDirectTerm 0 1 2 = directTable_0_1 2 :=
  directTerm_from_factors 0 1 2 43288 0 (-1) (directTable_0_1 2)
    (by decide +kernel) directSeed_43288 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_3 :
    pilotDirectTerm 0 1 3 = directTable_0_1 3 :=
  directTerm_from_factors 0 1 3 43288 0 1 (directTable_0_1 3)
    (by decide +kernel) directSeed_43288 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_4 :
    pilotDirectTerm 0 1 4 = directTable_0_1 4 :=
  directTerm_from_factors 0 1 4 43456 0 (-1) (directTable_0_1 4)
    (by decide +kernel) directSeed_43456 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_5 :
    pilotDirectTerm 0 1 5 = directTable_0_1 5 :=
  directTerm_from_factors 0 1 5 43456 0 1 (directTable_0_1 5)
    (by decide +kernel) directSeed_43456 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_6 :
    pilotDirectTerm 0 1 6 = directTable_0_1 6 :=
  directTerm_from_factors 0 1 6 44800 0 (-1) (directTable_0_1 6)
    (by decide +kernel) directSeed_44800 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_7 :
    pilotDirectTerm 0 1 7 = directTable_0_1 7 :=
  directTerm_from_factors 0 1 7 44800 0 1 (directTable_0_1 7)
    (by decide +kernel) directSeed_44800 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_8 :
    pilotDirectTerm 0 1 8 = directTable_0_1 8 :=
  directTerm_from_factors 0 1 8 39168 (-42) (-1) (directTable_0_1 8)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_9 :
    pilotDirectTerm 0 1 9 = directTable_0_1 9 :=
  directTerm_from_factors 0 1 9 39168 (-42) (-1) (directTable_0_1 9)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_10 :
    pilotDirectTerm 0 1 10 = directTable_0_1 10 :=
  directTerm_from_factors 0 1 10 76032 (-42) 1 (directTable_0_1 10)
    (by decide +kernel) directSeed_76032 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_11 :
    pilotDirectTerm 0 1 11 = directTable_0_1 11 :=
  directTerm_from_factors 0 1 11 76032 (-42) 1 (directTable_0_1 11)
    (by decide +kernel) directSeed_76032 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_12 :
    pilotDirectTerm 0 1 12 = directTable_0_1 12 :=
  directTerm_from_factors 0 1 12 829696 0 (-1) (directTable_0_1 12)
    (by decide +kernel) directSeed_829696 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_13 :
    pilotDirectTerm 0 1 13 = directTable_0_1 13 :=
  directTerm_from_factors 0 1 13 829696 0 1 (directTable_0_1 13)
    (by decide +kernel) directSeed_829696 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_14 :
    pilotDirectTerm 0 1 14 = directTable_0_1 14 :=
  directTerm_from_factors 0 1 14 6334720 0 (-1) (directTable_0_1 14)
    (by decide +kernel) directSeed_6334720 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_1_15 :
    pilotDirectTerm 0 1 15 = directTable_0_1 15 :=
  directTerm_from_factors 0 1 15 6334720 0 1 (directTable_0_1 15)
    (by decide +kernel) directSeed_6334720 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_0_1 : (∑ s : SpinIndex, directTable_0_1 s) = 0 := by
  decide +kernel

private def directTable_0_2 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, -42, -42, 42, 42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_2_0 :
    pilotDirectTerm 0 2 0 = directTable_0_2 0 :=
  directTerm_from_factors 0 2 0 71939 0 (-1) (directTable_0_2 0)
    (by decide +kernel) directSeed_71939 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_1 :
    pilotDirectTerm 0 2 1 = directTable_0_2 1 :=
  directTerm_from_factors 0 2 1 71939 0 1 (directTable_0_2 1)
    (by decide +kernel) directSeed_71939 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_2 :
    pilotDirectTerm 0 2 2 = directTable_0_2 2 :=
  directTerm_from_factors 0 2 2 71960 0 (-1) (directTable_0_2 2)
    (by decide +kernel) directSeed_71960 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_3 :
    pilotDirectTerm 0 2 3 = directTable_0_2 3 :=
  directTerm_from_factors 0 2 3 71960 0 1 (directTable_0_2 3)
    (by decide +kernel) directSeed_71960 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_4 :
    pilotDirectTerm 0 2 4 = directTable_0_2 4 :=
  directTerm_from_factors 0 2 4 72128 0 (-1) (directTable_0_2 4)
    (by decide +kernel) directSeed_72128 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_5 :
    pilotDirectTerm 0 2 5 = directTable_0_2 5 :=
  directTerm_from_factors 0 2 5 72128 0 1 (directTable_0_2 5)
    (by decide +kernel) directSeed_72128 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_6 :
    pilotDirectTerm 0 2 6 = directTable_0_2 6 :=
  directTerm_from_factors 0 2 6 73472 0 (-1) (directTable_0_2 6)
    (by decide +kernel) directSeed_73472 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_7 :
    pilotDirectTerm 0 2 7 = directTable_0_2 7 :=
  directTerm_from_factors 0 2 7 73472 0 1 (directTable_0_2 7)
    (by decide +kernel) directSeed_73472 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_8 :
    pilotDirectTerm 0 2 8 = directTable_0_2 8 :=
  directTerm_from_factors 0 2 8 76032 (-42) 1 (directTable_0_2 8)
    (by decide +kernel) directSeed_76032 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_9 :
    pilotDirectTerm 0 2 9 = directTable_0_2 9 :=
  directTerm_from_factors 0 2 9 76032 (-42) 1 (directTable_0_2 9)
    (by decide +kernel) directSeed_76032 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_10 :
    pilotDirectTerm 0 2 10 = directTable_0_2 10 :=
  directTerm_from_factors 0 2 10 39168 (-42) (-1) (directTable_0_2 10)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_11 :
    pilotDirectTerm 0 2 11 = directTable_0_2 11 :=
  directTerm_from_factors 0 2 11 39168 (-42) (-1) (directTable_0_2 11)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_12 :
    pilotDirectTerm 0 2 12 = directTable_0_2 12 :=
  directTerm_from_factors 0 2 12 858368 0 (-1) (directTable_0_2 12)
    (by decide +kernel) directSeed_858368 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_13 :
    pilotDirectTerm 0 2 13 = directTable_0_2 13 :=
  directTerm_from_factors 0 2 13 858368 0 1 (directTable_0_2 13)
    (by decide +kernel) directSeed_858368 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_14 :
    pilotDirectTerm 0 2 14 = directTable_0_2 14 :=
  directTerm_from_factors 0 2 14 6363392 0 (-1) (directTable_0_2 14)
    (by decide +kernel) directSeed_6363392 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_2_15 :
    pilotDirectTerm 0 2 15 = directTable_0_2 15 :=
  directTerm_from_factors 0 2 15 6363392 0 1 (directTable_0_2 15)
    (by decide +kernel) directSeed_6363392 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_0_2 : (∑ s : SpinIndex, directTable_0_2 s) = 0 := by
  decide +kernel

private def directTable_0_3 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_0_3_0 :
    pilotDirectTerm 0 3 0 = directTable_0_3 0 :=
  directTerm_from_factors 0 3 0 76035 0 (-1) (directTable_0_3 0)
    (by decide +kernel) directSeed_76035 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_1 :
    pilotDirectTerm 0 3 1 = directTable_0_3 1 :=
  directTerm_from_factors 0 3 1 76035 0 1 (directTable_0_3 1)
    (by decide +kernel) directSeed_76035 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_2 :
    pilotDirectTerm 0 3 2 = directTable_0_3 2 :=
  directTerm_from_factors 0 3 2 76056 0 (-1) (directTable_0_3 2)
    (by decide +kernel) directSeed_76056 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_3 :
    pilotDirectTerm 0 3 3 = directTable_0_3 3 :=
  directTerm_from_factors 0 3 3 76056 0 1 (directTable_0_3 3)
    (by decide +kernel) directSeed_76056 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_4 :
    pilotDirectTerm 0 3 4 = directTable_0_3 4 :=
  directTerm_from_factors 0 3 4 76224 0 (-1) (directTable_0_3 4)
    (by decide +kernel) directSeed_76224 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_5 :
    pilotDirectTerm 0 3 5 = directTable_0_3 5 :=
  directTerm_from_factors 0 3 5 76224 0 1 (directTable_0_3 5)
    (by decide +kernel) directSeed_76224 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_6 :
    pilotDirectTerm 0 3 6 = directTable_0_3 6 :=
  directTerm_from_factors 0 3 6 77568 0 (-1) (directTable_0_3 6)
    (by decide +kernel) directSeed_77568 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_7 :
    pilotDirectTerm 0 3 7 = directTable_0_3 7 :=
  directTerm_from_factors 0 3 7 77568 0 1 (directTable_0_3 7)
    (by decide +kernel) directSeed_77568 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_8 :
    pilotDirectTerm 0 3 8 = directTable_0_3 8 :=
  directTerm_from_factors 0 3 8 71936 0 (-1) (directTable_0_3 8)
    (by decide +kernel) directSeed_71936 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_9 :
    pilotDirectTerm 0 3 9 = directTable_0_3 9 :=
  directTerm_from_factors 0 3 9 71936 0 (-1) (directTable_0_3 9)
    (by decide +kernel) directSeed_71936 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_10 :
    pilotDirectTerm 0 3 10 = directTable_0_3 10 :=
  directTerm_from_factors 0 3 10 43264 0 (-1) (directTable_0_3 10)
    (by decide +kernel) directSeed_43264 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_11 :
    pilotDirectTerm 0 3 11 = directTable_0_3 11 :=
  directTerm_from_factors 0 3 11 43264 0 (-1) (directTable_0_3 11)
    (by decide +kernel) directSeed_43264 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_12 :
    pilotDirectTerm 0 3 12 = directTable_0_3 12 :=
  directTerm_from_factors 0 3 12 862464 0 (-1) (directTable_0_3 12)
    (by decide +kernel) directSeed_862464 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_13 :
    pilotDirectTerm 0 3 13 = directTable_0_3 13 :=
  directTerm_from_factors 0 3 13 862464 0 1 (directTable_0_3 13)
    (by decide +kernel) directSeed_862464 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_14 :
    pilotDirectTerm 0 3 14 = directTable_0_3 14 :=
  directTerm_from_factors 0 3 14 6367488 0 (-1) (directTable_0_3 14)
    (by decide +kernel) directSeed_6367488 (by decide +kernel) (by decide +kernel)

private theorem directTerm_0_3_15 :
    pilotDirectTerm 0 3 15 = directTable_0_3 15 :=
  directTerm_from_factors 0 3 15 6367488 0 1 (directTable_0_3 15)
    (by decide +kernel) directSeed_6367488 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_0_3 : (∑ s : SpinIndex, directTable_0_3 s) = 0 := by
  decide +kernel

private def directTable_1_0 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_0_0 :
    pilotDirectTerm 1 0 0 = directTable_1_0 0 :=
  directTerm_from_factors 1 0 0 113477 0 (-1) (directTable_1_0 0)
    (by decide +kernel) directSeed_113477 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_1 :
    pilotDirectTerm 1 0 1 = directTable_1_0 1 :=
  directTerm_from_factors 1 0 1 113477 0 1 (directTable_1_0 1)
    (by decide +kernel) directSeed_113477 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_2 :
    pilotDirectTerm 1 0 2 = directTable_1_0 2 :=
  directTerm_from_factors 1 0 2 113512 0 (-1) (directTable_1_0 2)
    (by decide +kernel) directSeed_113512 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_3 :
    pilotDirectTerm 1 0 3 = directTable_1_0 3 :=
  directTerm_from_factors 1 0 3 113512 0 1 (directTable_1_0 3)
    (by decide +kernel) directSeed_113512 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_4 :
    pilotDirectTerm 1 0 4 = directTable_1_0 4 :=
  directTerm_from_factors 1 0 4 113152 0 1 (directTable_1_0 4)
    (by decide +kernel) directSeed_113152 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_5 :
    pilotDirectTerm 1 0 5 = directTable_1_0 5 :=
  directTerm_from_factors 1 0 5 113152 0 (-1) (directTable_1_0 5)
    (by decide +kernel) directSeed_113152 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_6 :
    pilotDirectTerm 1 0 6 = directTable_1_0 6 :=
  directTerm_from_factors 1 0 6 110912 0 1 (directTable_1_0 6)
    (by decide +kernel) directSeed_110912 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_7 :
    pilotDirectTerm 1 0 7 = directTable_1_0 7 :=
  directTerm_from_factors 1 0 7 110912 0 (-1) (directTable_1_0 7)
    (by decide +kernel) directSeed_110912 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_8 :
    pilotDirectTerm 1 0 8 = directTable_1_0 8 :=
  directTerm_from_factors 1 0 8 125760 0 (-1) (directTable_1_0 8)
    (by decide +kernel) directSeed_125760 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_9 :
    pilotDirectTerm 1 0 9 = directTable_1_0 9 :=
  directTerm_from_factors 1 0 9 125760 0 (-1) (directTable_1_0 9)
    (by decide +kernel) directSeed_125760 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_10 :
    pilotDirectTerm 1 0 10 = directTable_1_0 10 :=
  directTerm_from_factors 1 0 10 211776 0 (-1) (directTable_1_0 10)
    (by decide +kernel) directSeed_211776 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_11 :
    pilotDirectTerm 1 0 11 = directTable_1_0 11 :=
  directTerm_from_factors 1 0 11 211776 0 (-1) (directTable_1_0 11)
    (by decide +kernel) directSeed_211776 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_12 :
    pilotDirectTerm 1 0 12 = directTable_1_0 12 :=
  directTerm_from_factors 1 0 12 1424192 0 (-1) (directTable_1_0 12)
    (by decide +kernel) directSeed_1424192 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_13 :
    pilotDirectTerm 1 0 13 = directTable_1_0 13 :=
  directTerm_from_factors 1 0 13 1424192 0 1 (directTable_1_0 13)
    (by decide +kernel) directSeed_1424192 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_14 :
    pilotDirectTerm 1 0 14 = directTable_1_0 14 :=
  directTerm_from_factors 1 0 14 10599232 0 (-1) (directTable_1_0 14)
    (by decide +kernel) directSeed_10599232 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_0_15 :
    pilotDirectTerm 1 0 15 = directTable_1_0 15 :=
  directTerm_from_factors 1 0 15 10599232 0 1 (directTable_1_0 15)
    (by decide +kernel) directSeed_10599232 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_1_0 : (∑ s : SpinIndex, directTable_1_0 s) = 0 := by
  decide +kernel

private def directTable_1_1 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, -42, -42, 42, 42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_1_0 :
    pilotDirectTerm 1 1 0 = directTable_1_1 0 :=
  directTerm_from_factors 1 1 0 125765 0 (-1) (directTable_1_1 0)
    (by decide +kernel) directSeed_125765 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_1 :
    pilotDirectTerm 1 1 1 = directTable_1_1 1 :=
  directTerm_from_factors 1 1 1 125765 0 1 (directTable_1_1 1)
    (by decide +kernel) directSeed_125765 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_2 :
    pilotDirectTerm 1 1 2 = directTable_1_1 2 :=
  directTerm_from_factors 1 1 2 125800 0 (-1) (directTable_1_1 2)
    (by decide +kernel) directSeed_125800 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_3 :
    pilotDirectTerm 1 1 3 = directTable_1_1 3 :=
  directTerm_from_factors 1 1 3 125800 0 1 (directTable_1_1 3)
    (by decide +kernel) directSeed_125800 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_4 :
    pilotDirectTerm 1 1 4 = directTable_1_1 4 :=
  directTerm_from_factors 1 1 4 125440 0 1 (directTable_1_1 4)
    (by decide +kernel) directSeed_125440 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_5 :
    pilotDirectTerm 1 1 5 = directTable_1_1 5 :=
  directTerm_from_factors 1 1 5 125440 0 (-1) (directTable_1_1 5)
    (by decide +kernel) directSeed_125440 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_6 :
    pilotDirectTerm 1 1 6 = directTable_1_1 6 :=
  directTerm_from_factors 1 1 6 123200 0 1 (directTable_1_1 6)
    (by decide +kernel) directSeed_123200 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_7 :
    pilotDirectTerm 1 1 7 = directTable_1_1 7 :=
  directTerm_from_factors 1 1 7 123200 0 (-1) (directTable_1_1 7)
    (by decide +kernel) directSeed_123200 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_8 :
    pilotDirectTerm 1 1 8 = directTable_1_1 8 :=
  directTerm_from_factors 1 1 8 113472 (-42) 1 (directTable_1_1 8)
    (by decide +kernel) directSeed_113472 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_9 :
    pilotDirectTerm 1 1 9 = directTable_1_1 9 :=
  directTerm_from_factors 1 1 9 113472 (-42) 1 (directTable_1_1 9)
    (by decide +kernel) directSeed_113472 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_10 :
    pilotDirectTerm 1 1 10 = directTable_1_1 10 :=
  directTerm_from_factors 1 1 10 224064 (-42) (-1) (directTable_1_1 10)
    (by decide +kernel) directSeed_224064 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_11 :
    pilotDirectTerm 1 1 11 = directTable_1_1 11 :=
  directTerm_from_factors 1 1 11 224064 (-42) (-1) (directTable_1_1 11)
    (by decide +kernel) directSeed_224064 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_12 :
    pilotDirectTerm 1 1 12 = directTable_1_1 12 :=
  directTerm_from_factors 1 1 12 1436480 0 (-1) (directTable_1_1 12)
    (by decide +kernel) directSeed_1436480 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_13 :
    pilotDirectTerm 1 1 13 = directTable_1_1 13 :=
  directTerm_from_factors 1 1 13 1436480 0 1 (directTable_1_1 13)
    (by decide +kernel) directSeed_1436480 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_14 :
    pilotDirectTerm 1 1 14 = directTable_1_1 14 :=
  directTerm_from_factors 1 1 14 10611520 0 (-1) (directTable_1_1 14)
    (by decide +kernel) directSeed_10611520 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_1_15 :
    pilotDirectTerm 1 1 15 = directTable_1_1 15 :=
  directTerm_from_factors 1 1 15 10611520 0 1 (directTable_1_1 15)
    (by decide +kernel) directSeed_10611520 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_1_1 : (∑ s : SpinIndex, directTable_1_1 s) = 0 := by
  decide +kernel

private def directTable_1_2 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 42, 42, -42, -42, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_2_0 :
    pilotDirectTerm 1 2 0 = directTable_1_2 0 :=
  directTerm_from_factors 1 2 0 211781 0 (-1) (directTable_1_2 0)
    (by decide +kernel) directSeed_211781 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_1 :
    pilotDirectTerm 1 2 1 = directTable_1_2 1 :=
  directTerm_from_factors 1 2 1 211781 0 1 (directTable_1_2 1)
    (by decide +kernel) directSeed_211781 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_2 :
    pilotDirectTerm 1 2 2 = directTable_1_2 2 :=
  directTerm_from_factors 1 2 2 211816 0 (-1) (directTable_1_2 2)
    (by decide +kernel) directSeed_211816 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_3 :
    pilotDirectTerm 1 2 3 = directTable_1_2 3 :=
  directTerm_from_factors 1 2 3 211816 0 1 (directTable_1_2 3)
    (by decide +kernel) directSeed_211816 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_4 :
    pilotDirectTerm 1 2 4 = directTable_1_2 4 :=
  directTerm_from_factors 1 2 4 211456 0 1 (directTable_1_2 4)
    (by decide +kernel) directSeed_211456 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_5 :
    pilotDirectTerm 1 2 5 = directTable_1_2 5 :=
  directTerm_from_factors 1 2 5 211456 0 (-1) (directTable_1_2 5)
    (by decide +kernel) directSeed_211456 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_6 :
    pilotDirectTerm 1 2 6 = directTable_1_2 6 :=
  directTerm_from_factors 1 2 6 209216 0 1 (directTable_1_2 6)
    (by decide +kernel) directSeed_209216 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_7 :
    pilotDirectTerm 1 2 7 = directTable_1_2 7 :=
  directTerm_from_factors 1 2 7 209216 0 (-1) (directTable_1_2 7)
    (by decide +kernel) directSeed_209216 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_8 :
    pilotDirectTerm 1 2 8 = directTable_1_2 8 :=
  directTerm_from_factors 1 2 8 224064 (-42) (-1) (directTable_1_2 8)
    (by decide +kernel) directSeed_224064 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_9 :
    pilotDirectTerm 1 2 9 = directTable_1_2 9 :=
  directTerm_from_factors 1 2 9 224064 (-42) (-1) (directTable_1_2 9)
    (by decide +kernel) directSeed_224064 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_10 :
    pilotDirectTerm 1 2 10 = directTable_1_2 10 :=
  directTerm_from_factors 1 2 10 113472 (-42) 1 (directTable_1_2 10)
    (by decide +kernel) directSeed_113472 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_11 :
    pilotDirectTerm 1 2 11 = directTable_1_2 11 :=
  directTerm_from_factors 1 2 11 113472 (-42) 1 (directTable_1_2 11)
    (by decide +kernel) directSeed_113472 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_12 :
    pilotDirectTerm 1 2 12 = directTable_1_2 12 :=
  directTerm_from_factors 1 2 12 1522496 0 (-1) (directTable_1_2 12)
    (by decide +kernel) directSeed_1522496 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_13 :
    pilotDirectTerm 1 2 13 = directTable_1_2 13 :=
  directTerm_from_factors 1 2 13 1522496 0 1 (directTable_1_2 13)
    (by decide +kernel) directSeed_1522496 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_14 :
    pilotDirectTerm 1 2 14 = directTable_1_2 14 :=
  directTerm_from_factors 1 2 14 10697536 0 (-1) (directTable_1_2 14)
    (by decide +kernel) directSeed_10697536 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_2_15 :
    pilotDirectTerm 1 2 15 = directTable_1_2 15 :=
  directTerm_from_factors 1 2 15 10697536 0 1 (directTable_1_2 15)
    (by decide +kernel) directSeed_10697536 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_1_2 : (∑ s : SpinIndex, directTable_1_2 s) = 0 := by
  decide +kernel

private def directTable_1_3 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_1_3_0 :
    pilotDirectTerm 1 3 0 = directTable_1_3 0 :=
  directTerm_from_factors 1 3 0 224069 0 (-1) (directTable_1_3 0)
    (by decide +kernel) directSeed_224069 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_1 :
    pilotDirectTerm 1 3 1 = directTable_1_3 1 :=
  directTerm_from_factors 1 3 1 224069 0 1 (directTable_1_3 1)
    (by decide +kernel) directSeed_224069 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_2 :
    pilotDirectTerm 1 3 2 = directTable_1_3 2 :=
  directTerm_from_factors 1 3 2 224104 0 (-1) (directTable_1_3 2)
    (by decide +kernel) directSeed_224104 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_3 :
    pilotDirectTerm 1 3 3 = directTable_1_3 3 :=
  directTerm_from_factors 1 3 3 224104 0 1 (directTable_1_3 3)
    (by decide +kernel) directSeed_224104 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_4 :
    pilotDirectTerm 1 3 4 = directTable_1_3 4 :=
  directTerm_from_factors 1 3 4 223744 0 1 (directTable_1_3 4)
    (by decide +kernel) directSeed_223744 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_5 :
    pilotDirectTerm 1 3 5 = directTable_1_3 5 :=
  directTerm_from_factors 1 3 5 223744 0 (-1) (directTable_1_3 5)
    (by decide +kernel) directSeed_223744 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_6 :
    pilotDirectTerm 1 3 6 = directTable_1_3 6 :=
  directTerm_from_factors 1 3 6 221504 0 1 (directTable_1_3 6)
    (by decide +kernel) directSeed_221504 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_7 :
    pilotDirectTerm 1 3 7 = directTable_1_3 7 :=
  directTerm_from_factors 1 3 7 221504 0 (-1) (directTable_1_3 7)
    (by decide +kernel) directSeed_221504 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_8 :
    pilotDirectTerm 1 3 8 = directTable_1_3 8 :=
  directTerm_from_factors 1 3 8 211776 0 1 (directTable_1_3 8)
    (by decide +kernel) directSeed_211776 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_9 :
    pilotDirectTerm 1 3 9 = directTable_1_3 9 :=
  directTerm_from_factors 1 3 9 211776 0 1 (directTable_1_3 9)
    (by decide +kernel) directSeed_211776 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_10 :
    pilotDirectTerm 1 3 10 = directTable_1_3 10 :=
  directTerm_from_factors 1 3 10 125760 0 1 (directTable_1_3 10)
    (by decide +kernel) directSeed_125760 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_11 :
    pilotDirectTerm 1 3 11 = directTable_1_3 11 :=
  directTerm_from_factors 1 3 11 125760 0 1 (directTable_1_3 11)
    (by decide +kernel) directSeed_125760 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_12 :
    pilotDirectTerm 1 3 12 = directTable_1_3 12 :=
  directTerm_from_factors 1 3 12 1534784 0 (-1) (directTable_1_3 12)
    (by decide +kernel) directSeed_1534784 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_13 :
    pilotDirectTerm 1 3 13 = directTable_1_3 13 :=
  directTerm_from_factors 1 3 13 1534784 0 1 (directTable_1_3 13)
    (by decide +kernel) directSeed_1534784 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_14 :
    pilotDirectTerm 1 3 14 = directTable_1_3 14 :=
  directTerm_from_factors 1 3 14 10709824 0 (-1) (directTable_1_3 14)
    (by decide +kernel) directSeed_10709824 (by decide +kernel) (by decide +kernel)

private theorem directTerm_1_3_15 :
    pilotDirectTerm 1 3 15 = directTable_1_3 15 :=
  directTerm_from_factors 1 3 15 10709824 0 1 (directTable_1_3 15)
    (by decide +kernel) directSeed_10709824 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_1_3 : (∑ s : SpinIndex, directTable_1_3 s) = 0 := by
  decide +kernel

private def directTable_2_0 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_0_0 :
    pilotDirectTerm 2 0 0 = directTable_2_0 0 :=
  directTerm_from_factors 2 0 0 38022 0 (-1) (directTable_2_0 0)
    (by decide +kernel) directSeed_38022 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_1 :
    pilotDirectTerm 2 0 1 = directTable_2_0 1 :=
  directTerm_from_factors 2 0 1 38022 0 1 (directTable_2_0 1)
    (by decide +kernel) directSeed_38022 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_2 :
    pilotDirectTerm 2 0 2 = directTable_2_0 2 :=
  directTerm_from_factors 2 0 2 38064 0 (-1) (directTable_2_0 2)
    (by decide +kernel) directSeed_38064 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_3 :
    pilotDirectTerm 2 0 3 = directTable_2_0 3 :=
  directTerm_from_factors 2 0 3 38064 0 1 (directTable_2_0 3)
    (by decide +kernel) directSeed_38064 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_4 :
    pilotDirectTerm 2 0 4 = directTable_2_0 4 :=
  directTerm_from_factors 2 0 4 38144 0 1 (directTable_2_0 4)
    (by decide +kernel) directSeed_38144 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_5 :
    pilotDirectTerm 2 0 5 = directTable_2_0 5 :=
  directTerm_from_factors 2 0 5 38144 0 1 (directTable_2_0 5)
    (by decide +kernel) directSeed_38144 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_6 :
    pilotDirectTerm 2 0 6 = directTable_2_0 6 :=
  directTerm_from_factors 2 0 6 39040 0 1 (directTable_2_0 6)
    (by decide +kernel) directSeed_39040 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_7 :
    pilotDirectTerm 2 0 7 = directTable_2_0 7 :=
  directTerm_from_factors 2 0 7 39040 0 1 (directTable_2_0 7)
    (by decide +kernel) directSeed_39040 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_8 :
    pilotDirectTerm 2 0 8 = directTable_2_0 8 :=
  directTerm_from_factors 2 0 8 62592 0 (-1) (directTable_2_0 8)
    (by decide +kernel) directSeed_62592 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_9 :
    pilotDirectTerm 2 0 9 = directTable_2_0 9 :=
  directTerm_from_factors 2 0 9 62592 0 1 (directTable_2_0 9)
    (by decide +kernel) directSeed_62592 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_10 :
    pilotDirectTerm 2 0 10 = directTable_2_0 10 :=
  directTerm_from_factors 2 0 10 234624 0 (-1) (directTable_2_0 10)
    (by decide +kernel) directSeed_234624 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_11 :
    pilotDirectTerm 2 0 11 = directTable_2_0 11 :=
  directTerm_from_factors 2 0 11 234624 0 1 (directTable_2_0 11)
    (by decide +kernel) directSeed_234624 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_12 :
    pilotDirectTerm 2 0 12 = directTable_2_0 12 :=
  directTerm_from_factors 2 0 12 1610880 0 (-1) (directTable_2_0 12)
    (by decide +kernel) directSeed_1610880 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_13 :
    pilotDirectTerm 2 0 13 = directTable_2_0 13 :=
  directTerm_from_factors 2 0 13 1610880 0 1 (directTable_2_0 13)
    (by decide +kernel) directSeed_1610880 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_14 :
    pilotDirectTerm 2 0 14 = directTable_2_0 14 :=
  directTerm_from_factors 2 0 14 12620928 0 (-1) (directTable_2_0 14)
    (by decide +kernel) directSeed_12620928 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_0_15 :
    pilotDirectTerm 2 0 15 = directTable_2_0 15 :=
  directTerm_from_factors 2 0 15 12620928 0 1 (directTable_2_0 15)
    (by decide +kernel) directSeed_12620928 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_2_0 : (∑ s : SpinIndex, directTable_2_0 s) = 0 := by
  decide +kernel

private def directTable_2_1 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 42, 42, -42, -42, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_1_0 :
    pilotDirectTerm 2 1 0 = directTable_2_1 0 :=
  directTerm_from_factors 2 1 0 38150 0 (-1) (directTable_2_1 0)
    (by decide +kernel) directSeed_38150 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_1 :
    pilotDirectTerm 2 1 1 = directTable_2_1 1 :=
  directTerm_from_factors 2 1 1 38150 0 1 (directTable_2_1 1)
    (by decide +kernel) directSeed_38150 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_2 :
    pilotDirectTerm 2 1 2 = directTable_2_1 2 :=
  directTerm_from_factors 2 1 2 38192 0 (-1) (directTable_2_1 2)
    (by decide +kernel) directSeed_38192 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_3 :
    pilotDirectTerm 2 1 3 = directTable_2_1 3 :=
  directTerm_from_factors 2 1 3 38192 0 1 (directTable_2_1 3)
    (by decide +kernel) directSeed_38192 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_4 :
    pilotDirectTerm 2 1 4 = directTable_2_1 4 :=
  directTerm_from_factors 2 1 4 38016 (-42) (-1) (directTable_2_1 4)
    (by decide +kernel) directSeed_38016 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_5 :
    pilotDirectTerm 2 1 5 = directTable_2_1 5 :=
  directTerm_from_factors 2 1 5 38016 (-42) (-1) (directTable_2_1 5)
    (by decide +kernel) directSeed_38016 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_6 :
    pilotDirectTerm 2 1 6 = directTable_2_1 6 :=
  directTerm_from_factors 2 1 6 39168 (-42) 1 (directTable_2_1 6)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_7 :
    pilotDirectTerm 2 1 7 = directTable_2_1 7 :=
  directTerm_from_factors 2 1 7 39168 (-42) 1 (directTable_2_1 7)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_8 :
    pilotDirectTerm 2 1 8 = directTable_2_1 8 :=
  directTerm_from_factors 2 1 8 62720 0 (-1) (directTable_2_1 8)
    (by decide +kernel) directSeed_62720 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_9 :
    pilotDirectTerm 2 1 9 = directTable_2_1 9 :=
  directTerm_from_factors 2 1 9 62720 0 1 (directTable_2_1 9)
    (by decide +kernel) directSeed_62720 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_10 :
    pilotDirectTerm 2 1 10 = directTable_2_1 10 :=
  directTerm_from_factors 2 1 10 234752 0 (-1) (directTable_2_1 10)
    (by decide +kernel) directSeed_234752 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_11 :
    pilotDirectTerm 2 1 11 = directTable_2_1 11 :=
  directTerm_from_factors 2 1 11 234752 0 1 (directTable_2_1 11)
    (by decide +kernel) directSeed_234752 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_12 :
    pilotDirectTerm 2 1 12 = directTable_2_1 12 :=
  directTerm_from_factors 2 1 12 1611008 0 (-1) (directTable_2_1 12)
    (by decide +kernel) directSeed_1611008 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_13 :
    pilotDirectTerm 2 1 13 = directTable_2_1 13 :=
  directTerm_from_factors 2 1 13 1611008 0 1 (directTable_2_1 13)
    (by decide +kernel) directSeed_1611008 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_14 :
    pilotDirectTerm 2 1 14 = directTable_2_1 14 :=
  directTerm_from_factors 2 1 14 12621056 0 (-1) (directTable_2_1 14)
    (by decide +kernel) directSeed_12621056 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_1_15 :
    pilotDirectTerm 2 1 15 = directTable_2_1 15 :=
  directTerm_from_factors 2 1 15 12621056 0 1 (directTable_2_1 15)
    (by decide +kernel) directSeed_12621056 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_2_1 : (∑ s : SpinIndex, directTable_2_1 s) = 0 := by
  decide +kernel

private def directTable_2_2 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, -42, -42, 42, 42, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_2_0 :
    pilotDirectTerm 2 2 0 = directTable_2_2 0 :=
  directTerm_from_factors 2 2 0 39046 0 (-1) (directTable_2_2 0)
    (by decide +kernel) directSeed_39046 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_1 :
    pilotDirectTerm 2 2 1 = directTable_2_2 1 :=
  directTerm_from_factors 2 2 1 39046 0 1 (directTable_2_2 1)
    (by decide +kernel) directSeed_39046 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_2 :
    pilotDirectTerm 2 2 2 = directTable_2_2 2 :=
  directTerm_from_factors 2 2 2 39088 0 (-1) (directTable_2_2 2)
    (by decide +kernel) directSeed_39088 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_3 :
    pilotDirectTerm 2 2 3 = directTable_2_2 3 :=
  directTerm_from_factors 2 2 3 39088 0 1 (directTable_2_2 3)
    (by decide +kernel) directSeed_39088 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_4 :
    pilotDirectTerm 2 2 4 = directTable_2_2 4 :=
  directTerm_from_factors 2 2 4 39168 (-42) 1 (directTable_2_2 4)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_5 :
    pilotDirectTerm 2 2 5 = directTable_2_2 5 :=
  directTerm_from_factors 2 2 5 39168 (-42) 1 (directTable_2_2 5)
    (by decide +kernel) directSeed_39168 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_6 :
    pilotDirectTerm 2 2 6 = directTable_2_2 6 :=
  directTerm_from_factors 2 2 6 38016 (-42) (-1) (directTable_2_2 6)
    (by decide +kernel) directSeed_38016 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_7 :
    pilotDirectTerm 2 2 7 = directTable_2_2 7 :=
  directTerm_from_factors 2 2 7 38016 (-42) (-1) (directTable_2_2 7)
    (by decide +kernel) directSeed_38016 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_8 :
    pilotDirectTerm 2 2 8 = directTable_2_2 8 :=
  directTerm_from_factors 2 2 8 63616 0 (-1) (directTable_2_2 8)
    (by decide +kernel) directSeed_63616 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_9 :
    pilotDirectTerm 2 2 9 = directTable_2_2 9 :=
  directTerm_from_factors 2 2 9 63616 0 1 (directTable_2_2 9)
    (by decide +kernel) directSeed_63616 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_10 :
    pilotDirectTerm 2 2 10 = directTable_2_2 10 :=
  directTerm_from_factors 2 2 10 235648 0 (-1) (directTable_2_2 10)
    (by decide +kernel) directSeed_235648 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_11 :
    pilotDirectTerm 2 2 11 = directTable_2_2 11 :=
  directTerm_from_factors 2 2 11 235648 0 1 (directTable_2_2 11)
    (by decide +kernel) directSeed_235648 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_12 :
    pilotDirectTerm 2 2 12 = directTable_2_2 12 :=
  directTerm_from_factors 2 2 12 1611904 0 (-1) (directTable_2_2 12)
    (by decide +kernel) directSeed_1611904 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_13 :
    pilotDirectTerm 2 2 13 = directTable_2_2 13 :=
  directTerm_from_factors 2 2 13 1611904 0 1 (directTable_2_2 13)
    (by decide +kernel) directSeed_1611904 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_14 :
    pilotDirectTerm 2 2 14 = directTable_2_2 14 :=
  directTerm_from_factors 2 2 14 12621952 0 (-1) (directTable_2_2 14)
    (by decide +kernel) directSeed_12621952 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_2_15 :
    pilotDirectTerm 2 2 15 = directTable_2_2 15 :=
  directTerm_from_factors 2 2 15 12621952 0 1 (directTable_2_2 15)
    (by decide +kernel) directSeed_12621952 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_2_2 : (∑ s : SpinIndex, directTable_2_2 s) = 0 := by
  decide +kernel

private def directTable_2_3 (s : SpinIndex) : ℤ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[s.val]?.getD 0

private theorem directTerm_2_3_0 :
    pilotDirectTerm 2 3 0 = directTable_2_3 0 :=
  directTerm_from_factors 2 3 0 39174 0 (-1) (directTable_2_3 0)
    (by decide +kernel) directSeed_39174 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_1 :
    pilotDirectTerm 2 3 1 = directTable_2_3 1 :=
  directTerm_from_factors 2 3 1 39174 0 1 (directTable_2_3 1)
    (by decide +kernel) directSeed_39174 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_2 :
    pilotDirectTerm 2 3 2 = directTable_2_3 2 :=
  directTerm_from_factors 2 3 2 39216 0 (-1) (directTable_2_3 2)
    (by decide +kernel) directSeed_39216 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_3 :
    pilotDirectTerm 2 3 3 = directTable_2_3 3 :=
  directTerm_from_factors 2 3 3 39216 0 1 (directTable_2_3 3)
    (by decide +kernel) directSeed_39216 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_4 :
    pilotDirectTerm 2 3 4 = directTable_2_3 4 :=
  directTerm_from_factors 2 3 4 39040 0 (-1) (directTable_2_3 4)
    (by decide +kernel) directSeed_39040 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_5 :
    pilotDirectTerm 2 3 5 = directTable_2_3 5 :=
  directTerm_from_factors 2 3 5 39040 0 (-1) (directTable_2_3 5)
    (by decide +kernel) directSeed_39040 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_6 :
    pilotDirectTerm 2 3 6 = directTable_2_3 6 :=
  directTerm_from_factors 2 3 6 38144 0 (-1) (directTable_2_3 6)
    (by decide +kernel) directSeed_38144 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_7 :
    pilotDirectTerm 2 3 7 = directTable_2_3 7 :=
  directTerm_from_factors 2 3 7 38144 0 (-1) (directTable_2_3 7)
    (by decide +kernel) directSeed_38144 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_8 :
    pilotDirectTerm 2 3 8 = directTable_2_3 8 :=
  directTerm_from_factors 2 3 8 63744 0 (-1) (directTable_2_3 8)
    (by decide +kernel) directSeed_63744 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_9 :
    pilotDirectTerm 2 3 9 = directTable_2_3 9 :=
  directTerm_from_factors 2 3 9 63744 0 1 (directTable_2_3 9)
    (by decide +kernel) directSeed_63744 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_10 :
    pilotDirectTerm 2 3 10 = directTable_2_3 10 :=
  directTerm_from_factors 2 3 10 235776 0 (-1) (directTable_2_3 10)
    (by decide +kernel) directSeed_235776 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_11 :
    pilotDirectTerm 2 3 11 = directTable_2_3 11 :=
  directTerm_from_factors 2 3 11 235776 0 1 (directTable_2_3 11)
    (by decide +kernel) directSeed_235776 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_12 :
    pilotDirectTerm 2 3 12 = directTable_2_3 12 :=
  directTerm_from_factors 2 3 12 1612032 0 (-1) (directTable_2_3 12)
    (by decide +kernel) directSeed_1612032 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_13 :
    pilotDirectTerm 2 3 13 = directTable_2_3 13 :=
  directTerm_from_factors 2 3 13 1612032 0 1 (directTable_2_3 13)
    (by decide +kernel) directSeed_1612032 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_14 :
    pilotDirectTerm 2 3 14 = directTable_2_3 14 :=
  directTerm_from_factors 2 3 14 12622080 0 (-1) (directTable_2_3 14)
    (by decide +kernel) directSeed_12622080 (by decide +kernel) (by decide +kernel)

private theorem directTerm_2_3_15 :
    pilotDirectTerm 2 3 15 = directTable_2_3 15 :=
  directTerm_from_factors 2 3 15 12622080 0 1 (directTable_2_3 15)
    (by decide +kernel) directSeed_12622080 (by decide +kernel) (by decide +kernel)

private theorem directTableSum_2_3 : (∑ s : SpinIndex, directTable_2_3 s) = 0 := by
  decide +kernel

end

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
