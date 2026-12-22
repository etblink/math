import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! LOCAL CANDIDATE (not staged, not qualified). Exact static union-find certificates over `ℂ`, with rows derived
from a row oracle.

Compared with `NativeStaticChecker` (over `ZMod P`):
* ratios and inverses are exact Gaussian rationals `(a + b i) / d`, stored as unnormalised triples, so the
  conclusion is directly about complex solutions and no modular rank lifting is needed;
* a record stores no row coefficients: it stores which generator and output state its row comes from, and
  the columns of the surviving terms. `derive` recomputes the row with the caller's `genRow` and `inZ`
  (Lean's own generator terms and zero-weight test), and checks every column's state.
The soundness theorem is generic in `genRow`, `inZ` and the record tree; the semantic link to Lean's
operators is in `NativeUniqueness`. -/
set_option autoImplicit false

namespace FCP.NativeExact

/-! Gaussian rationals. -/
abbrev GQ := ℤ × ℤ × ℕ

def qmul (x y : GQ) : GQ := (x.1 * y.1 - x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, x.2.2 * y.2.2)
def qadd (x y : GQ) : GQ :=
  if x.2.2 = y.2.2 then (x.1 + y.1, x.2.1 + y.2.1, x.2.2)
  else (x.1 * y.2.2 + y.1 * x.2.2, x.2.1 * y.2.2 + y.2.1 * x.2.2, x.2.2 * y.2.2)
def qneg (x : GQ) : GQ := (-x.1, -x.2.1, x.2.2)
def qone : GQ := (1, 0, 1)
def qisZero (x : GQ) : Bool := x.1 == 0 && x.2.1 == 0
def qeq (x y : GQ) : Bool := x.1 * y.2.2 == y.1 * x.2.2 && x.2.1 * y.2.2 == y.2.1 * x.2.2

noncomputable def toC (x : GQ) : ℂ := ((x.1 : ℂ) + (x.2.1 : ℂ) * Complex.I) / (x.2.2 : ℂ)

def Pos (x : GQ) : Prop := x.2.2 ≠ 0

theorem pos_mul {x y : GQ} (hx : Pos x) (hy : Pos y) : Pos (qmul x y) := Nat.mul_ne_zero hx hy
theorem pos_add {x y : GQ} (hx : Pos x) (hy : Pos y) : Pos (qadd x y) := by
  unfold qadd Pos; split_ifs
  · exact hx
  · exact Nat.mul_ne_zero hx hy
theorem pos_neg {x : GQ} (hx : Pos x) : Pos (qneg x) := hx
theorem pos_one : Pos qone := one_ne_zero

theorem toC_mul {x y : GQ} (hx : Pos x) (hy : Pos y) : toC (qmul x y) = toC x * toC y := by
  have hx' : (x.2.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  have hy' : (y.2.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  unfold toC qmul
  field_simp
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem toC_add {x y : GQ} (hx : Pos x) (hy : Pos y) : toC (qadd x y) = toC x + toC y := by
  have hx' : (x.2.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  have hy' : (y.2.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  unfold toC qadd
  split_ifs with h
  · rw [h] at hx' ⊢
    field_simp
    push_cast
    ring
  · field_simp
    push_cast
    ring

theorem toC_neg (x : GQ) : toC (qneg x) = -toC x := by
  unfold toC qneg; push_cast; ring

theorem toC_one : toC qone = 1 := by simp [toC, qone]

theorem qeq_sound {x y : GQ} (hx : Pos x) (hy : Pos y) (h : qeq x y = true) : toC x = toC y := by
  have hx' : (x.2.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  have hy' : (y.2.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  unfold qeq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (x.1 : ℂ) * (y.2.2 : ℂ) = (y.1 : ℂ) * (x.2.2 : ℂ) := by exact_mod_cast h1
  have e2 : (x.2.1 : ℂ) * (y.2.2 : ℂ) = (y.2.1 : ℂ) * (x.2.2 : ℂ) := by exact_mod_cast h2
  unfold toC
  rw [div_eq_div_iff hx' hy']
  linear_combination e1 + Complex.I * e2

theorem qisZero_sound {x : GQ} (h : qisZero x = true) : toC x = 0 := by
  unfold qisZero at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp [toC, h.1, h.2]

/-! Records. -/
abbrev Row := List (ℕ × GQ)

structure Rec where
  time : ℕ
  dead : Bool
  parent : ℕ
  ratio : GQ
  g : ℕ
  m : ℕ
  cols : List ℕ
  inv : GQ
  flip : Bool
  st : ℕ

def Rec.none : Rec := ⟨0, false, 0, (0, 0, 1), 0, 0, [], (1, 0, 1), false, 0⟩

/-- Signed field: low bit is the sign. -/
def sgn (v : ℕ) : ℤ := if v % 2 = 1 then -((v / 2 : ℕ) : ℤ) else ((v / 2 : ℕ) : ℤ)

def decCols : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % 2 ^ 17 :: decCols k (x >>> 17)

/-- Little-endian layout: `time 17 | dead 1 | parent 17 | ratio (a 24, b 24, d-1 8) | g 6 | m 24 | ncols 6 |
inv (a 24, b 24, d-1 8) | flip 1 | st 24 | ncols × col 17`. Denominators are stored minus one, so every
decoded denominator is positive. -/
def decRec (x : ℕ) : Rec :=
  ⟨x % 2 ^ 17, (x >>> 17) % 2 = 1, (x >>> 18) % 2 ^ 17,
    (sgn ((x >>> 35) % 2 ^ 24), sgn ((x >>> 59) % 2 ^ 24), (x >>> 83) % 2 ^ 8 + 1),
    (x >>> 91) % 2 ^ 6, (x >>> 97) % 2 ^ 24,
    decCols ((x >>> 121) % 2 ^ 6) (x >>> 208),
    (sgn ((x >>> 127) % 2 ^ 24), sgn ((x >>> 151) % 2 ^ 24), (x >>> 175) % 2 ^ 8 + 1),
    (x >>> 183) % 2 = 1, (x >>> 184) % 2 ^ 24⟩

theorem decRec_ratio_pos (x : ℕ) : Pos (decRec x).ratio := Nat.succ_ne_zero _
theorem decRec_inv_pos (x : ℕ) : Pos (decRec x).inv := Nat.succ_ne_zero _

inductive ST where
  | leaf : ℕ → ST
  | node : ℕ → ST → ST → ST

def leafAt : ST → ℕ → ℕ
  | .leaf x, _ => x
  | .node k l r, i => if i < k then leafAt l i else leafAt r (i - k)

/-- 16 records per leaf; the low 10 bits of a leaf give its slot width. -/
def recAt (st : ST) (n j : ℕ) : Rec :=
  if j < n then
    let L := leafAt st (j / 16)
    let sl := L % 1024
    decRec ((L >>> (10 + sl * (j % 16))) % 2 ^ sl)
  else Rec.none

theorem recAt_ratio_pos (st : ST) (n j : ℕ) : Pos (recAt st n j).ratio := by
  unfold recAt; split_ifs
  · exact decRec_ratio_pos _
  · exact Nat.one_ne_zero

theorem recAt_inv_pos (st : ST) (n j : ℕ) : Pos (recAt st n j).inv := by
  unfold recAt; split_ifs
  · exact decRec_inv_pos _
  · exact Nat.one_ne_zero

section Checker
variable (st : ST) (n : ℕ) (genRow : ℕ → ℕ → List (ℕ × GQ)) (inZ : ℕ → Bool)

/-- `find_at f t j = (g, ρ, d)`: `c j = ρ * c g`, with `d → c g = 0`, using only records of time `< t`. -/
def find_at : ℕ → ℕ → ℕ → ℕ × GQ × Bool
  | 0, _, j => (j, qone, false)
  | f + 1, t, j =>
    match recAt st n j with
    | ⟨τ, dd, p, r, _, _, _, _, _, _⟩ =>
      if τ = 0 ∨ t ≤ τ then (j, qone, false)
      else if dd then (j, qone, true)
      else match find_at f t p with
        | (g, ρ, d) => (g, qmul r ρ, d)

def addTo (g : ℕ) (a : GQ) : List (ℕ × GQ) → List (ℕ × GQ)
  | [] => [(g, a)]
  | h :: t => if g = h.1 then (h.1, qadd a h.2) :: t else h :: addTo g a t

def grp (t : ℕ) : Row → List (ℕ × GQ) → List (ℕ × GQ)
  | [], acc => acc
  | e :: r, acc =>
    match find_at st n 40 t e.1 with
    | (g, ρ, d) => grp t r (if d then acc else addTo g (qmul e.2 ρ) acc)

/-- Pair kept terms with their declared columns, checking each column's state. -/
def zipCheck : List (ℕ × GQ) → List ℕ → Option Row
  | [], [] => some []
  | t :: ts, c :: cs =>
    if (recAt st n c).st = t.1 ∧ c < n then (zipCheck ts cs).map ((c, t.2) :: ·) else none
  | _, _ => none

/-- Keep nonzero terms on zero-weight states. Consecutive terms with the same state reuse the previous
zero-weight test (`keepM_eq_filter`). -/
def memoZ (prev : Option (ℕ × Bool)) (s : ℕ) : Bool :=
  match prev with
  | some (s', b) => if s' = s then b else inZ s
  | none => inZ s

def keepM : Option (ℕ × Bool) → List (ℕ × GQ) → List (ℕ × GQ)
  | _, [] => []
  | prev, t :: ts =>
    let z := memoZ inZ prev t.1
    if z && !qisZero t.2 then t :: keepM (some (t.1, z)) ts else keepM (some (t.1, z)) ts

/-- The row of a record: the generator's terms at its output state, keeping nonzero terms on zero-weight
states, with their declared columns. -/
def derive (e : Rec) : Option Row :=
  zipCheck st n (keepM inZ none (genRow e.g e.m)) e.cols

def checkEntry (j : ℕ) : Bool :=
  match recAt st n j with
  | ⟨τ, dd, p, r, gg, mm, cs, inv, fl, ss⟩ =>
    if τ = 0 then true else
    match derive st n genRow inZ ⟨τ, dd, p, r, gg, mm, cs, inv, fl, ss⟩ with
    | none => false
    | some row =>
      match (grp st n τ row []).filter (fun x => !qisZero x.2) with
      | [(g, a)] => g == j && dd && qeq (qmul a inv) qone
      | [(g1, a1), (g2, a2)] =>
        if fl then g1 == j && !dd && p == g2 && qeq r (qneg (qmul a2 inv)) && qeq (qmul a1 inv) qone
        else g2 == j && !dd && p == g1 && qeq r (qneg (qmul a1 inv)) && qeq (qmul a2 inv) qone
      | _ => false

def finalEntry (T r0 j : ℕ) : Bool :=
  match find_at st n 40 T j with
  | (g, _, d) => d || g == r0

def checkRange (T r0 a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkEntry st n genRow inZ (a + k) && finalEntry st n T r0 (a + k) &&
      checkRange T r0 a k

end Checker

theorem memoZ_eq (inZ : ℕ → Bool) (prev : Option (ℕ × Bool)) (s : ℕ)
    (hp : ∀ s b, prev = some (s, b) → b = inZ s) : memoZ inZ prev s = inZ s := by
  rcases prev with _ | ⟨s', b⟩
  · rfl
  · show (if s' = s then b else inZ s) = inZ s
    split_ifs with h
    · rw [hp s' b rfl, h]
    · rfl

theorem keepM_eq_filter (inZ : ℕ → Bool) : ∀ (L : List (ℕ × GQ)) (prev : Option (ℕ × Bool)),
    (∀ s b, prev = some (s, b) → b = inZ s) →
    keepM inZ prev L = L.filter fun t => inZ t.1 && !qisZero t.2
  | [], _, _ => rfl
  | t :: ts, prev, hp => by
    have hz := memoZ_eq inZ prev t.1 hp
    have ih := keepM_eq_filter inZ ts (some (t.1, inZ t.1)) (by
      intro s b h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1, h.2])
    unfold keepM
    simp only [hz, List.filter_cons]
    split_ifs <;> simp_all

section Soundness
variable (c : ℕ → ℂ) (st : ST) (n : ℕ) (genRow : ℕ → ℕ → List (ℕ × GQ)) (inZ : ℕ → Bool)

noncomputable def dotC (r : Row) : ℂ := (r.map fun e => toC e.2 * c e.1).sum

/-- Rows of a list with positive denominators. -/
def RowPos (r : Row) : Prop := ∀ e ∈ r, Pos e.2

def ValidRec (j : ℕ) (e : Rec) : Prop :=
  e.time ≠ 0 → ((e.dead = true → c j = 0) ∧ (e.dead = false → c j = toC e.ratio * c e.parent))

def GoodBefore (t : ℕ) : Prop := ∀ j, (recAt st n j).time < t → ValidRec c j (recAt st n j)

theorem find_at_sound : ∀ (f t j g : ℕ) (ρ : GQ) (d : Bool), GoodBefore c st n t →
    find_at st n f t j = (g, ρ, d) → Pos ρ ∧ c j = toC ρ * c g ∧ (d = true → c g = 0)
  | 0, t, j, g, ρ, d, _, h => by
    simp only [find_at, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨pos_one, by rw [toC_one, one_mul], by simp⟩
  | f + 1, t, j, g, ρ, d, hg, h => by
    unfold find_at at h
    have hpos := recAt_ratio_pos st n j
    rcases hr : recAt st n j with ⟨τ, dd, p, r, gg, mm, cs, inv, fl, ss⟩
    rw [hr] at h hpos
    simp only at h hpos
    split_ifs at h with h1 h2
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨pos_one, by rw [toC_one, one_mul], by simp⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hlt : (recAt st n j).time < t := by rw [hr]; simp only; omega
      have hv := hg j hlt
      rw [hr] at hv
      have hτ : τ ≠ 0 := by omega
      exact ⟨pos_one, by rw [toC_one, one_mul], fun _ => (hv hτ).1 h2⟩
    · rcases hf : find_at st n f t p with ⟨g', ρ', d'⟩
      rw [hf] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hlt : (recAt st n j).time < t := by rw [hr]; simp only; omega
      have hv := hg j hlt
      rw [hr] at hv
      have hτ : τ ≠ 0 := by omega
      have hl := (hv hτ).2 (by simpa using h2)
      obtain ⟨ihp, ih1, ih2⟩ := find_at_sound f t p g' ρ' d' hg hf
      refine ⟨pos_mul hpos ihp, ?_, ih2⟩
      simp only at hl
      rw [hl, ih1, toC_mul hpos ihp]
      ring

noncomputable def sumG (L : List (ℕ × GQ)) : ℂ := (L.map fun x => toC x.2 * c x.1).sum

theorem addTo_pos (g : ℕ) (a : GQ) (ha : Pos a) : ∀ L : List (ℕ × GQ), RowPos L → RowPos (addTo g a L)
  | [], _ => by intro e he; simp [addTo] at he; rw [he]; exact ha
  | h :: t, hL => by
    unfold addTo
    split_ifs
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact pos_add ha (hL h (by simp))
      · exact hL e (by simp [he])
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hL _ (by simp)
      · exact addTo_pos g a ha t (fun e he => hL e (by simp [he])) e he

theorem sumG_addTo (g : ℕ) (a : GQ) (ha : Pos a) : ∀ L : List (ℕ × GQ), RowPos L →
    sumG c (addTo g a L) = toC a * c g + sumG c L
  | [], _ => by simp [addTo, sumG]
  | h :: t, hL => by
    unfold addTo
    split_ifs with hg
    · simp only [sumG, List.map_cons, List.sum_cons]
      rw [toC_add ha (hL h (by simp)), hg]
      ring
    · have ih := sumG_addTo g a ha t (fun e he => hL e (by simp [he]))
      simp only [sumG, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

theorem sumG_grp (t : ℕ) (hg : GoodBefore c st n t) :
    ∀ (row : Row) (acc : List (ℕ × GQ)), RowPos row → RowPos acc →
      RowPos (grp st n t row acc) ∧ sumG c (grp st n t row acc) = sumG c acc + dotC c row
  | [], acc, _, hacc => by simp [grp, dotC, hacc]
  | e :: row, acc, hrow, hacc => by
    unfold grp
    rcases hf : find_at st n 40 t e.1 with ⟨g, ρ, d⟩
    obtain ⟨hρ, h1, h2⟩ := find_at_sound c st n 40 t e.1 g ρ d hg hf
    simp only
    have he : Pos e.2 := hrow e (by simp)
    have hrow' : RowPos row := fun x hx => hrow x (by simp [hx])
    split_ifs with hd
    · obtain ⟨ihp, ih⟩ := sumG_grp t hg row acc hrow' hacc
      refine ⟨ihp, ?_⟩
      rw [ih]
      simp only [dotC, List.map_cons, List.sum_cons]
      rw [h1, h2 hd]
      ring
    · have hacc' := addTo_pos g (qmul e.2 ρ) (pos_mul he hρ) acc hacc
      obtain ⟨ihp, ih⟩ := sumG_grp t hg row _ hrow' hacc'
      refine ⟨ihp, ?_⟩
      rw [ih, sumG_addTo c g _ (pos_mul he hρ) acc hacc, toC_mul he hρ]
      simp only [dotC, List.map_cons, List.sum_cons]
      rw [h1]
      ring

theorem sumG_filter : ∀ L : List (ℕ × GQ), sumG c (L.filter (fun x => !qisZero x.2)) = sumG c L
  | [] => rfl
  | h :: t => by
    have ih := sumG_filter t
    by_cases h0 : qisZero h.2 = true
    · rw [List.filter_cons_of_neg (by simp [h0])]
      simp only [sumG, List.map_cons, List.sum_cons, qisZero_sound h0, zero_mul, zero_add] at ih ⊢
      exact ih
    · rw [List.filter_cons_of_pos (by simp [h0])]
      simp only [sumG, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

theorem filter_pos (L : List (ℕ × GQ)) (h : RowPos L) : RowPos (L.filter (fun x => !qisZero x.2)) :=
  fun e he => h e (List.mem_of_mem_filter he)

theorem inv_cancel {a i : GQ} (ha : Pos a) (hi : Pos i) (h : qeq (qmul a i) qone = true) :
    toC a * toC i = 1 := by
  rw [← toC_mul ha hi, qeq_sound (pos_mul ha hi) pos_one h, toC_one]

theorem neg_mul_eq {r a i : GQ} (hr : Pos r) (ha : Pos a) (hi : Pos i) (h : qeq r (qneg (qmul a i)) = true) :
    toC r = -(toC a * toC i) := by
  rw [qeq_sound hr (pos_neg (pos_mul ha hi)) h, toC_neg, toC_mul ha hi]

/-- A checked record is valid once all earlier records are valid and its derived row vanishes. -/
theorem checkEntry_sound (j : ℕ) (hc : checkEntry st n genRow inZ j = true)
    (hg : GoodBefore c st n (recAt st n j).time)
    (hrow : ∀ row, derive st n genRow inZ (recAt st n j) = some row → RowPos row ∧ dotC c row = 0) :
    ValidRec c j (recAt st n j) := by
  unfold checkEntry at hc
  have hrp := recAt_ratio_pos st n j
  have hip := recAt_inv_pos st n j
  rcases hr : recAt st n j with ⟨τ, dd, p, r, gg, mm, cs, inv, fl, ss⟩
  rw [hr] at hc hg hrow hrp hip
  simp only at hc hg hrp hip
  intro hτ
  simp only at hτ ⊢
  simp only [hτ, ite_false] at hc
  split at hc
  · cases hc
  · rename_i row hder
    obtain ⟨hrowpos, hrow0⟩ := hrow row hder
    obtain ⟨hgp, hgs⟩ := sumG_grp c st n τ hg row [] hrowpos (by simp [RowPos])
    have hsum : sumG c ((grp st n τ row []).filter (fun x => !qisZero x.2)) = 0 := by
      rw [sumG_filter, hgs, hrow0]
      simp [sumG]
    have hfp := filter_pos _ hgp
    split at hc
    · rename_i g a heq
      rw [heq] at hsum hfp
      have ha : Pos a := hfp (g, a) (by simp)
      simp only [sumG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hd⟩, hi⟩ := hc
      have hcan := inv_cancel ha hip hi
      refine ⟨fun _ => ?_, fun h => by simp [hd] at h⟩
      calc c g = (toC a * toC inv) * c g := by rw [hcan, one_mul]
        _ = toC inv * (toC a * c g) := by ring
        _ = 0 := by rw [hsum, mul_zero]
    · rename_i g1 a1 g2 a2 heq
      rw [heq] at hsum hfp
      have ha1 : Pos a1 := hfp (g1, a1) (by simp)
      have ha2 : Pos a2 := hfp (g2, a2) (by simp)
      simp only [sumG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      split_ifs at hc with hf
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨hj, hd⟩, hp⟩, hrr⟩, hi⟩ := hc
        refine ⟨fun h => by simp [hd] at h, fun _ => ?_⟩
        rw [← hj, neg_mul_eq hrp ha2 hip hrr, hp]
        have hcan := inv_cancel ha1 hip hi
        have e1 : c g1 = toC inv * (toC a1 * c g1) := by
          calc c g1 = (toC a1 * toC inv) * c g1 := by rw [hcan, one_mul]
            _ = _ := by ring
        have e2 : toC a1 * c g1 = -(toC a2 * c g2) := by linear_combination hsum
        rw [e1, e2]
        ring
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨hj, hd⟩, hp⟩, hrr⟩, hi⟩ := hc
        refine ⟨fun h => by simp [hd] at h, fun _ => ?_⟩
        rw [← hj, neg_mul_eq hrp ha1 hip hrr, hp]
        have hcan := inv_cancel ha2 hip hi
        have e1 : c g2 = toC inv * (toC a2 * c g2) := by
          calc c g2 = (toC a2 * toC inv) * c g2 := by rw [hcan, one_mul]
            _ = _ := by ring
        have e2 : toC a2 * c g2 = -(toC a1 * c g1) := by linear_combination hsum
        rw [e1, e2]
        ring
    · cases hc

theorem recAt_out (j : ℕ) (hj : ¬ j < n) : recAt st n j = Rec.none := by
  simp [recAt, hj]

theorem all_valid (hc : ∀ j < n, checkEntry st n genRow inZ j = true)
    (hrows : ∀ j < n, (recAt st n j).time ≠ 0 →
      ∀ row, derive st n genRow inZ (recAt st n j) = some row → RowPos row ∧ dotC c row = 0) :
    ∀ t, GoodBefore c st n t := by
  intro t
  induction t with
  | zero => intro j h; omega
  | succ t ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact ih j h
    · by_cases hjn : j < n
      · by_cases hτ : (recAt st n j).time = 0
        · intro h0; exact absurd hτ h0
        · exact checkEntry_sound c st n genRow inZ j (hc j hjn) (h ▸ ih) (hrows j hjn hτ)
      · rw [recAt_out st n j hjn]; intro h0; simp [Rec.none] at h0

theorem checkRange_spec (T r0 a : ℕ) : ∀ k, checkRange st n genRow inZ T r0 a k = true →
    ∀ j, a ≤ j → j < a + k →
      checkEntry st n genRow inZ j = true ∧ finalEntry st n T r0 j = true
  | 0, _, j, h1, h2 => by omega
  | k + 1, h, j, h1, h2 => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨he, hf⟩, hr⟩ := h
    by_cases hj : j = a + k
    · subst hj; exact ⟨he, hf⟩
    · exact checkRange_spec T r0 a k hr j h1 (by omega)

/-- Every complex solution of the derived rows lies on the line through `r0`. -/
theorem line_of_checks (T r0 : ℕ)
    (hc : ∀ j < n, checkEntry st n genRow inZ j = true ∧ finalEntry st n T r0 j = true)
    (hrows : ∀ j < n, (recAt st n j).time ≠ 0 →
      ∀ row, derive st n genRow inZ (recAt st n j) = some row → RowPos row ∧ dotC c row = 0) :
    ∀ j < n, c j = 0 ∨ c j = toC (find_at st n 40 T j).2.1 * c r0 := by
  intro j hj
  have hg := all_valid c st n genRow inZ (fun j hj => (hc j hj).1) hrows T
  rcases hf : find_at st n 40 T j with ⟨g, ρ, d⟩
  obtain ⟨_, h1, h2⟩ := find_at_sound c st n 40 T j g ρ d hg hf
  have hfin := (hc j hj).2
  unfold finalEntry at hfin
  rw [hf] at hfin
  simp only [Bool.or_eq_true, beq_iff_eq] at hfin
  rcases hfin with hd | hr
  · left; rw [h1, h2 hd, mul_zero]
  · right; simp only; rw [h1, hr]

end Soundness

#print axioms line_of_checks
#print axioms checkRange_spec

end FCP.NativeExact
