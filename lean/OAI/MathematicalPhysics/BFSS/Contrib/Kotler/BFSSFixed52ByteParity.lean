import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52CompactRows

/-! Exact byte parity lookup for the qualified compact evaluator.
The literal is checked exhaustively on Fin 256, and the decomposition
is proved for arbitrary natural numbers, not inferred from replay. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedMask

def byteParityMask : ℕ :=
  47758914269546354982683078068829456704164423862093743397580034411621752859030

def byteLookup (m : ℕ) : ℤ :=
  if byteParityMask.testBit (m % 256) then -1 else 1

theorem byteLookup_fin :
    ∀ b : Fin 256, byteLookup b.val = (-1 : ℤ) ^ recursivePopcount 8 b.val := by
  decide +kernel

#print axioms byteLookup_fin

theorem recursivePopcount_mod (d j m : ℕ) (h : d ≤ j) :
    recursivePopcount d (m % 2 ^ j) = recursivePopcount d m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hd : d < j := by omega
    simp only [recursivePopcount, Nat.testBit_mod_two_pow, decide_eq_true hd, Bool.true_and,
      ih (by omega : d ≤ j)]

#print axioms recursivePopcount_mod

theorem byteLookup_eq (m : ℕ) :
    byteLookup m = (-1 : ℤ) ^ recursivePopcount 8 m := by
  let b : Fin 256 := ⟨m % 256, Nat.mod_lt _ (by decide)⟩
  have hb : byteLookup m = byteLookup b.val := by
    unfold byteLookup
    change (if byteParityMask.testBit (m % 256) then -1 else 1) =
      (if byteParityMask.testBit (m % 256 % 256) then -1 else 1)
    rw [Nat.mod_mod]
  calc
    byteLookup m = byteLookup b.val := hb
    _ = (-1 : ℤ) ^ recursivePopcount 8 b.val := byteLookup_fin b
    _ = (-1 : ℤ) ^ recursivePopcount 8 m := by
      have hval : b.val = m % 2 ^ 8 := rfl
      have hcount : recursivePopcount 8 b.val = recursivePopcount 8 m :=
        (congrArg (recursivePopcount 8) hval).trans
          (recursivePopcount_mod 8 8 m (by decide))
      exact congrArg (fun k : ℕ => (-1 : ℤ) ^ k) hcount

#print axioms byteLookup_eq

theorem recursivePopcount_split (a b m : ℕ) :
    recursivePopcount (a+b) m =
      recursivePopcount a m + recursivePopcount b (m >>> a) := by
  induction b with
  | zero => simp [recursivePopcount]
  | succ b ih =>
    calc
      recursivePopcount (a+(b+1)) m =
          recursivePopcount (a+b) m + (if m.testBit (a+b) then 1 else 0) := by
        rw [Nat.add_succ, recursivePopcount]
      _ = recursivePopcount a m +
          (recursivePopcount b (m >>> a) + (if (m >>> a).testBit b then 1 else 0)) := by
        rw [ih, Nat.testBit_shiftRight, Nat.add_assoc]
      _ = _ := rfl

#print axioms recursivePopcount_split

def byteSign24 (m : ℕ) : ℤ :=
  byteLookup m * byteLookup (m >>> 8) * byteLookup (m >>> 16)

theorem byteSign24_eq (m : ℕ) :
    byteSign24 m = (-1 : ℤ) ^ recursivePopcount 24 m := by
  unfold byteSign24
  simp only [byteLookup_eq, ← pow_add]
  rw [← recursivePopcount_split 8 8 m, ← recursivePopcount_split 16 8 m]

#print axioms byteSign24_eq

def byteSign (m : Occupation) (j : ℕ) : ℤ :=
  byteSign24 (m.val &&& (2 ^ j - 1))

theorem byteSign_eq (m : Occupation) (j : ℕ) :
    byteSign m j = compactSign m j := by
  unfold byteSign compactSign
  exact byteSign24_eq _

#print axioms byteSign_eq

def byteRow (rs : List OccupationRecord) (p q : Source48Label) (w : ℤ) :
    List (ℕ × ℤ) :=
  rs.map fun r =>
    let mid := xorMask r.1 q.1
    ((xorMask mid p.1).val, r.2 * w *
      byteSign r.1 (q.1.val + q.2.val) *
      byteSign mid (p.1.val + p.2.val))

theorem byteRow_eq (rs : List OccupationRecord) (p q : Source48Label) (w : ℤ) :
    byteRow rs p q w = compactRow rs p q w := by
  unfold byteRow compactRow
  simp only [byteSign_eq]

#print axioms byteRow_eq

theorem rowPhaseRecords_eq_byteRow (rs : List OccupationRecord) (i : SpaceIndex)
    (p : Source48Label) (w : ℤ) :
    rowPhaseRecords rs i p w =
      byteRow rs p (arithmeticPartner i p) (arithmeticRowSign i p * w) := by
  rw [byteRow_eq, compactRow_eq]

#print axioms rowPhaseRecords_eq_byteRow

theorem byte_pilot_controls :
    byteRow pilotSeed (0,0) (12,0) (-1) = pilotRealEven ∧
    byteRow pilotSeed (0,1) (12,1) 1 = pilotRealOdd := by
  decide +kernel

#print axioms byte_pilot_controls

end FCP.BFSSFixed52
