import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SeedData
import Mathlib.Algebra.BigOperators.Fin

/-! Decode the frozen packed seed and certify a nonzero diagonal Yukawa coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open scoped BigOperators

private def hexDigit (c : Char) : Nat :=
  if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def lookupBlock (m : Nat) : List Char → ℤ
  | a :: b :: c :: d :: e :: f :: tail =>
    let index := ((16 * hexDigit a + hexDigit b) * 16 + hexDigit c) * 16 + hexDigit d
    if m = index then (Int.ofNat (16 * hexDigit e + hexDigit f) - 128)
    else if m < index then 0 else lookupBlock m tail
  | _ => 0

/-- Missing sparse entries have value zero. -/
def seedCoefficient (m : Nat) : ℤ :=
  lookupBlock (m % 65536) (seedBlocks[m / 65536]?.getD "").toList

/-- The sign of the low-bit mask, including the boundary bit only for an odd spin label. -/
def lowSign (m bit : Nat) : ℤ :=
  (-1) ^ (((List.range bit).filter (fun j => m.testBit j)).length)

def firstColorBit (s : Nat) : Nat := 3 * (s / 2) + 1
def secondColorBit (s : Nat) : Nat := 3 * (s / 2) + 2

def middleMask (s m : Nat) : Nat :=
  m ^^^ (2 ^ firstColorBit s)

def predecessorMask (s m : Nat) : Nat :=
  middleMask s m ^^^ (2 ^ secondColorBit s)

/-- The diagonal gamma on axis eight has sign +1 then −1. -/
def axisEightSign (s : Nat) : ℤ := if s < 8 then 1 else -1

/-- Integer coordinate of the packed ordered bilinear, before the common factor i. -/
def diagonalSeedTerm (s m : Nat) : ℤ :=
  let k := s % 2
  axisEightSign s * seedCoefficient (predecessorMask s m) *
    lowSign (middleMask s m) (firstColorBit s + k) *
    lowSign (predecessorMask s m) (secondColorBit s + k) *
    (-1) ^ k

theorem fixedSeed_occupationAnchor : seedCoefficient 41600 = 21 := by
  decide

#print axioms fixedSeed_occupationAnchor

/-- Only the sixteen predecessor gathers are needed at this output mask. -/
theorem fixedSeed_diagonalAnchor :
    (∑ s : Fin 16, diagonalSeedTerm s.val 41728) = -84 := by
  decide

#print axioms fixedSeed_diagonalAnchor
end FCP.BFSSFixed52
