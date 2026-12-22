import Mathlib.Basic.Complex.Basic
import NativeExactChecker
import NativeInZData

/-! LOCAL CANDIDATE (not staged, not qualified). Kernel-evaluable arithmetic for native rows (light imports).

* `prefMask m`: all 25 prefix parities of `m` in one number (`prefMask_spec`);
* `phaseExp`: the Gaussian-unit exponent of a Majorana pair at an output state;
* `genRowT T m`: the states and Gaussian-integer coefficients of a term list at output `m`;
* `inZ s`: the zero-weight test, as four linear forms in the bit counts of the eight octal digits of `s`
  (the four diagonal torus generators; see `NativeSupport`). -/
set_option autoImplicit false

namespace FCP.NativeCompute
open FCP.NativeExact

/-- `prefPar u j`: parity of the bits of `u` strictly below `j`. -/
def prefPar (u : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => prefPar u j ^^ u.testBit j

theorem prefPar_xor (u k : ℕ) : ∀ j, prefPar (u ^^^ 2 ^ k) j = (prefPar u j ^^ decide (k < j))
  | 0 => by simp [prefPar]
  | j + 1 => by
    simp only [prefPar, prefPar_xor u k j, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h1 : k < j
    · have h2 : k < j + 1 := by omega
      have h3 : ¬ k = j := by omega
      simp [h1, h2, h3]
    · by_cases h3 : k = j
      · subst h3; simp
      · have h2 : ¬ k < j + 1 := by omega
        simp [h1, h2, h3]

/-! All prefix parities in one number. -/
def pmRec (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if ((pmRec m j).testBit j ^^ m.testBit j) then pmRec m j ||| 2 ^ (j + 1) else pmRec m j

theorem pmRec_spec (m : ℕ) : ∀ j k, (pmRec m j).testBit k = (decide (k ≤ j) && prefPar m k)
  | 0, k => by
    simp only [pmRec, Nat.zero_testBit]
    cases k with
    | zero => simp [prefPar]
    | succ k => simp
  | j + 1, k => by
    have ih := pmRec_spec m j
    have hj : (pmRec m j).testBit j = prefPar m j := by rw [ih j]; simp
    unfold pmRec
    rw [hj]
    by_cases hb : (prefPar m j ^^ m.testBit j) = true
    · rw [ite_eq_left hb, Nat.testBit_or, ih k, Nat.testBit_two_pow]
      by_cases hk : k = j + 1
      · subst hk
        have : prefPar m (j + 1) = true := by simpa [prefPar] using hb
        simp [this]
      · have hk' : ¬ (j + 1 = k) := fun h => hk h.symm
        simp only [hk', decide_false, Bool.or_false]
        by_cases hkj : k ≤ j
        · have : k ≤ j + 1 := by omega
          simp [hkj, this]
        · have : ¬ k ≤ j + 1 := by omega
          simp [hkj, this]
    · rw [ite_eq_right hb, ih k]
      by_cases hk : k = j + 1
      · subst hk
        have : prefPar m (j + 1) = false := by simpa [prefPar] using hb
        simp [this]
      · by_cases hkj : k ≤ j
        · have : k ≤ j + 1 := by omega
          simp [hkj, this]
        · have h1 : ¬ k ≤ j + 1 := by omega
          simp [hkj, h1]

/-- All 25 prefix parities of `m`. -/
def prefMask (m : ℕ) : ℕ := pmRec m 24

theorem prefMask_spec (m j : ℕ) (hj : j ≤ 24) : (prefMask m).testBit j = prefPar m j := by
  rw [prefMask, pmRec_spec]; simp [hj]

/-! Gaussian units `i^e`. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- The phase exponent of `θ_p θ_q` at output `m`, from prefix parities of `m` only.
Labels are `(mode, parity)`; `jr = mode_r + parity_r` is the length of the Jordan–Wigner string. -/
def phaseExp (pm ip sp iq sq : ℕ) : ℕ :=
  let jp := ip + sp
  let jq := iq + sq
  (sq + sp + 2 * b2n (pm.testBit jq ^^ decide (ip < jq) ^^ decide (iq < jq)) +
    2 * b2n (pm.testBit jp ^^ decide (ip < jp))) % 4

/-! Rows. -/
/-- Numeric term `(mode p, parity p, mode q, parity q, coefficient)`. -/
abbrev Term := ℕ × ℕ × ℕ × ℕ × ℤ

def re4 (e : ℕ) : ℤ := if e = 0 then 1 else if e = 2 then -1 else 0
def im4 (e : ℕ) : ℤ := if e = 1 then 1 else if e = 3 then -1 else 0

def termVal (pm : ℕ) (u : Term) : GQ :=
  let e := phaseExp pm u.1 u.2.1 u.2.2.1 u.2.2.2.1
  (u.2.2.2.2 * re4 e, u.2.2.2.2 * im4 e, 1)

def termState (m : ℕ) (u : Term) : ℕ := m ^^^ 2 ^ u.1 ^^^ 2 ^ u.2.2.1

def genRowT (T : List Term) (m : ℕ) : List (ℕ × GQ) :=
  let pm := prefMask m
  T.map fun u => (termState m u, termVal pm u)

/-! Zero-weight test. -/
/-- Bit count of a 3-bit digit, from the table `0,1,1,2,1,2,2,3` packed two bits per entry. -/
def pc3T (d : ℕ) : ℕ := (59796 >>> (2 * d)) % 4

def digitPc (s a : ℕ) : ℕ := pc3T ((s >>> (3 * a)) % 8)

/-- Reference form of the torus weights: `tw s a = 3 - 2 n_a`, `n_a` the bit count of octal digit `a`. -/
def tw (s a : ℕ) : ℤ := 3 - 2 * (digitPc s a : ℤ)

/-- The four torus weights (divided by a common nonzero factor), with signs read off the torus generators
`P07, P13, P25, P46` (`NativeSupport`). -/
def F0 (s : ℕ) : ℤ := -tw s 0 - tw s 1 - tw s 2 - tw s 3 + tw s 4 + tw s 5 + tw s 6 + tw s 7
def F1 (s : ℕ) : ℤ := tw s 0 + tw s 1 - tw s 2 - tw s 3 + tw s 4 + tw s 5 - tw s 6 - tw s 7
def F2 (s : ℕ) : ℤ := -tw s 0 + tw s 1 + tw s 2 - tw s 3 - tw s 4 + tw s 5 + tw s 6 - tw s 7
def F3 (s : ℕ) : ℤ := -tw s 0 + tw s 1 - tw s 2 + tw s 3 - tw s 4 + tw s 5 - tw s 6 + tw s 7

def tabL (v : ℕ) : ℕ := (FCP.NativeInZData.tabLo >>> (24 * v)) % 2 ^ 24
def tabH (v : ℕ) : ℕ := (FCP.NativeInZData.tabHi >>> (24 * v)) % 2 ^ 24

/-- The zero-weight test by two table lookups (`NativeSupport.inZ_iff`: equivalent, for `s < 2^24`, to
`F0 s = F1 s = F2 s = F3 s = 0`). -/
def inZ (s : ℕ) : Bool := tabL (s % 4096) + tabH (s >>> 12) == FCP.NativeInZData.laneTarget

/-! Fast term form for the kernel: the constant parts of `phaseExp` precomputed, unit coefficients. -/
/-- `(mask, jp, cp, jq, cq, s0, neg)`. -/
abbrev FTerm := ℕ × ℕ × Bool × ℕ × Bool × ℕ × Bool

def toFast (u : Term) : FTerm :=
  (2 ^ u.1 ^^^ 2 ^ u.2.2.1, u.1 + u.2.1, decide (u.1 < u.1 + u.2.1), u.2.2.1 + u.2.2.2.1,
    (decide (u.1 < u.2.2.1 + u.2.2.2.1) ^^ decide (u.2.2.1 < u.2.2.1 + u.2.2.2.1)), u.2.2.2.1 + u.2.1,
    decide (u.2.2.2.2 < 0))

def unitQ (e : ℕ) : GQ := if e = 0 then (1, 0, 1) else if e = 1 then (0, 1, 1) else if e = 2 then (-1, 0, 1) else (0, -1, 1)

def fastVal (pm : ℕ) (f : FTerm) : GQ :=
  unitQ ((f.2.2.2.2.2.1 + 2 * b2n (pm.testBit f.2.2.2.1 ^^ f.2.2.2.2.1) +
    2 * b2n (pm.testBit f.2.1 ^^ f.2.2.1) + 2 * b2n f.2.2.2.2.2.2) % 4)

def fastRow (F : List FTerm) (m : ℕ) : List (ℕ × GQ) :=
  let pm := prefMask m
  F.map fun f => (m ^^^ f.1, fastVal pm f)

theorem termState_eq (m : ℕ) (u : Term) : termState m u = m ^^^ (toFast u).1 := by
  simp only [termState, toFast, Nat.xor_assoc]

theorem unit_lemma (E : ℕ) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    unitQ ((E + 2 * b2n (decide (c < 0))) % 4) = (c * re4 (E % 4), c * im4 (E % 4), 1) := by
  have h4 : E % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases hc with rfl | rfl
  · have : decide ((1 : ℤ) < 0) = false := by decide
    rw [this]
    simp only [b2n, Bool.false_eq_true, ite_false, mul_zero, add_zero]
    rcases (by omega : E % 4 = 0 ∨ E % 4 = 1 ∨ E % 4 = 2 ∨ E % 4 = 3) with h | h | h | h <;>
      simp [unitQ, re4, im4, h]
  · have : decide ((-1 : ℤ) < 0) = true := by decide
    rw [this]
    simp only [b2n, ite_true, mul_one]
    have e2 : (E + 2) % 4 = (E % 4 + 2) % 4 := by omega
    rw [e2]
    rcases (by omega : E % 4 = 0 ∨ E % 4 = 1 ∨ E % 4 = 2 ∨ E % 4 = 3) with h | h | h | h <;>
      simp [unitQ, re4, im4, h]

theorem fastVal_eq (pm : ℕ) (u : Term) (hu : u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1) :
    fastVal pm (toFast u) = termVal pm u := by
  obtain ⟨ip, sp, iq, sq, c⟩ := u
  simp only at hu
  simp only [fastVal, toFast, termVal, phaseExp, Bool.xor_assoc]
  exact unit_lemma _ c hu

/-- Rows of unit-coefficient term lists agree with the reference rows. -/
theorem fastRow_eq (T : List Term) (hT : ∀ u ∈ T, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1) (m : ℕ) :
    fastRow (T.map toFast) m = genRowT T m := by
  simp only [fastRow, genRowT, List.map_map]
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp, termState_eq, fastVal_eq _ u (hT u hu)]

end FCP.NativeCompute
