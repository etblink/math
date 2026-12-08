import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52IntegerGather

/-! Kernel-reducible row labels and exact real/imaginary integer residuals. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier
open scoped BigOperators

/-- Recover the numerical spin from mode and Majorana phase. -/
def arithmeticSpin (p : Source48Label) : SpinIndex :=
  ⟨2 * (p.1.val / 3) + p.2.val, by
    have h := p.1.isLt
    have h' := p.2.isLt
    omega⟩

/-- The mode's color is unchanged by the spatial spin rotation. -/
def arithmeticColor (p : Source48Label) : Fin 3 :=
  ⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩

def arithmeticLabel (a : SpinIndex) (c : Fin 3) : Source48Label :=
  (⟨3 * (a.val / 2) + c.val, by
      have h := a.isLt
      have h' := c.isLt
      omega⟩, ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩)

theorem arithmetic_paired_label :
    ∀ a : SpinIndex, ∀ c : ColorIndex 2,
      pairedLabelEquiv (a, c) = arithmeticLabel a c := by
  decide

#print axioms arithmetic_paired_label

theorem arithmetic_spin_color :
    ∀ p : Source48Label, pairedLabelEquiv.symm p =
      (arithmeticSpin p, arithmeticColor p) := by
  decide

#print axioms arithmetic_spin_color

def arithmeticPartner (i : SpaceIndex) (p : Source48Label) : Source48Label :=
  arithmeticLabel (starPartnerSpin i (arithmeticSpin p)) (arithmeticColor p)

def arithmeticRowSign (i : SpaceIndex) (p : Source48Label) : ℤ :=
  starSpinSign i (arithmeticSpin p)

theorem arithmetic_partner_sign (i : SpaceIndex) (p : Source48Label) :
    starPartner i p = arithmeticPartner i p ∧
      starRowSign i p = arithmeticRowSign i p := by
  constructor
  · unfold starPartner arithmeticPartner
    rw [arithmetic_spin_color]
    exact arithmetic_paired_label _ _
  · unfold starRowSign arithmeticRowSign
    rw [arithmetic_spin_color]

#print axioms arithmetic_partner_sign

def phaseReal (n : ℕ) : ℤ :=
  if n = 0 then 1 else if n = 2 then -1 else 0

def phaseImag (n : ℕ) : ℤ :=
  if n = 1 then 1 else 0

private theorem phase_split (n : ℕ) (hn : n ≤ 2) :
    Complex.I ^ n = (phaseReal n : ℂ) + (phaseImag n : ℂ) * Complex.I := by
  interval_cases n <;> norm_num [phaseReal, phaseImag, Complex.I_sq]

def residualIntegerTerm (f : Fin (2 ^ 24) → ℤ) (i : SpaceIndex)
    (p : Source48Label) (m : Fin (2 ^ 24)) : ℤ :=
  arithmeticRowSign i p * packedPairInteger f p (arithmeticPartner i p) m

def residualPhase (i : SpaceIndex) (p : Source48Label) : ℕ :=
  p.2.val + (arithmeticPartner i p).2.val

def residualReal (f : Fin (2 ^ 24) → ℤ) (i : SpaceIndex) (m : Fin (2 ^ 24)) : ℤ :=
  ∑ p : Source48Label, residualIntegerTerm f i p m * phaseReal (residualPhase i p)

def residualImag (f : Fin (2 ^ 24) → ℤ) (i : SpaceIndex) (m : Fin (2 ^ 24)) : ℤ :=
  ∑ p : Source48Label, residualIntegerTerm f i p m * phaseImag (residualPhase i p)

private theorem term_split (z : ℤ) (n : ℕ) (hn : n ≤ 2) :
    (z : ℂ) * Complex.I ^ n =
      ((z * phaseReal n : ℤ) : ℂ) +
        ((z * phaseImag n : ℤ) : ℂ) * Complex.I := by
  rw [phase_split n hn]
  push_cast
  ring

/-- Exactly two integer residual sums, no floating point or complex equality test. -/
theorem packedStarResidual_integer_split (f : Fin (2 ^ 24) → ℤ)
    (i : SpaceIndex) (m : Fin (2 ^ 24)) :
    packedStarResidual f i m =
      (residualReal f i m : ℂ) + (residualImag f i m : ℂ) * Complex.I := by
  unfold packedStarResidual residualReal residualImag
  simp only [Int.cast_sum]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [(arithmetic_partner_sign i p).1, (arithmetic_partner_sign i p).2]
  change (residualIntegerTerm f i p m : ℂ) * Complex.I ^ residualPhase i p =
    ((residualIntegerTerm f i p m * phaseReal (residualPhase i p) : ℤ) : ℂ) +
      ((residualIntegerTerm f i p m * phaseImag (residualPhase i p) : ℤ) : ℂ) * Complex.I
  apply term_split
  unfold residualPhase
  have h := p.2.isLt
  have h' := (arithmeticPartner i p).2.isLt
  omega

#print axioms packedStarResidual_integer_split

end FCP.BFSSFixed52
