import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! LOCAL CANDIDATE (not staged, not qualified). Static, time-stamped union-find certificates over `ZMod P`.

Why static: the sequential checker (`NativeUFChecker`) keeps a mutable trie. The kernel caches every
intermediate value, about 0.5 MB per step (measured on 1,200 steps), so 79,711 steps cannot fit in 4 GB.

Here the certificate is the *final* union-find map. Each unknown `j` carries a record: time `τ_j`
(0 means it is never linked), `dead`, `parent`, `ratio`, and its own justification `(row, inv, flip)`.
`find_at t j` follows only records with time `< t`, which is the union-find state just before step `t`.
Each record is checked independently (`checkEntry`), and soundness follows by induction on time, so the
check can be split into independent declarations over ranges of `j`.

Arithmetic is on naturals mod `P`, with semantics in `ZMod P`. Inverses are supplied and checked, so no
primality is used. -/
set_option autoImplicit false

namespace FCP.SeedStatic

abbrev P : ℕ := 2147483497
abbrev R := ZMod P
abbrev Row := List (ℕ × ℕ)

def dotN (c : ℕ → R) (r : Row) : R := (r.map fun e => (e.2 : R) * c e.1).sum

structure Rec where
  time : ℕ
  dead : Bool
  parent : ℕ
  ratio : ℕ
  row : Row
  inv : ℕ
  flip : Bool

def Rec.none : Rec := ⟨0, false, 0, 0, [], 0, false⟩

/-! Packed records, little-endian:
`time 17 | dead 1 | parent 17 | ratio 31 | inv 31 | flip 1 | len 4 | len × (unknown 17 | residue 31)`.
A leaf literal holds 16 consecutive records in fixed 486-bit slots. -/
def decEntries : ℕ → ℕ → Row × ℕ
  | 0, x => ([], x)
  | m + 1, x =>
    match decEntries m (x >>> 48) with
    | (row, rest) => ((x % 2 ^ 17, (x >>> 17) % 2 ^ 31) :: row, rest)

def decRec (x : ℕ) : Rec × ℕ :=
  match decEntries ((x >>> 98) % 16) (x >>> 102) with
  | (row, rest) =>
    (⟨x % 2 ^ 17, (x >>> 17) % 2 = 1, (x >>> 18) % 2 ^ 17, (x >>> 35) % 2 ^ 31, row,
      (x >>> 66) % 2 ^ 31, (x >>> 97) % 2 = 1⟩, rest)

/-- Static tree of leaf literals; `node k l r` has `k` leaves on the left. -/
inductive ST where
  | leaf : ℕ → ST
  | node : ℕ → ST → ST → ST

def leafAt : ST → ℕ → ℕ
  | .leaf x, _ => x
  | .node k l r, i => if i < k then leafAt l i else leafAt r (i - k)

/-- Fixed 486-bit slots (rows have at most 8 entries), so a lookup shifts the leaf once and then decodes a
small number. The first layout decoded the records of a leaf sequentially; the kernel caches every
intermediate, and that exceeded 4 GiB on a 2,000-unknown segment. -/
def recAt (st : ST) (n j : ℕ) : Rec :=
  if j < n then (decRec ((leafAt st (j / 16) >>> (486 * (j % 16))) % 2 ^ 486)).1 else Rec.none

/-- `find_at f st n t j = (g, ρ, d)`: `c j = ρ * c g`, with `d → c g = 0`, using only records of time `< t`. -/
def find_at : ℕ → ST → ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0, _, _, _, j => (j, 1, false)
  | f + 1, st, n, t, j =>
    match recAt st n j with
    | ⟨τ, dd, p, r, _, _, _⟩ =>
      if τ = 0 ∨ t ≤ τ then (j, 1, false)
      else if dd then (j, 1, true)
      else match find_at f st n t p with
        | (g, ρ, d) => (g, r * ρ % P, d)

def addTo (g a : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(g, a % P)]
  | h :: t => if g = h.1 then (h.1, (a + h.2) % P) :: t else h :: addTo g a t

def grp (st : ST) (n t : ℕ) : Row → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | e :: r, acc =>
    match find_at 40 st n t e.1 with
    | (g, ρ, d) => grp st n t r (if d then acc else addTo g (e.2 * ρ % P) acc)

/-- The record of `j` is reproduced by its own row at its own time. -/
def checkEntry (st : ST) (n j : ℕ) : Bool :=
  match recAt st n j with
  | ⟨τ, dd, p, r, row, inv, fl⟩ =>
    if τ = 0 then true else
    match (grp st n τ row []).filter (fun x => x.2 != 0) with
    | [(g, a)] => g == j && dd && a * inv % P == 1
    | [(g1, a1), (g2, a2)] =>
      if fl then g1 == j && !dd && p == g2 && r == (P - 1) * a2 % P * inv % P && a1 * inv % P == 1
      else g2 == j && !dd && p == g1 && r == (P - 1) * a1 % P * inv % P && a2 * inv % P == 1
    | _ => false

/-- After all records (time bound `T`), `j` resolves to a dead root or to the declared root `r0`. -/
def finalEntry (st : ST) (n T r0 j : ℕ) : Bool :=
  match find_at 40 st n T j with
  | (g, _, d) => d || g == r0

def checkRange (st : ST) (n T r0 : ℕ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkEntry st n (a + k) && finalEntry st n T r0 (a + k) && checkRange st n T r0 a k

section Soundness
variable (c : ℕ → R) (st : ST) (n : ℕ)

def ValidRec (j : ℕ) (e : Rec) : Prop :=
  e.time ≠ 0 → ((e.dead = true → c j = 0) ∧ (e.dead = false → c j = (e.ratio : R) * c e.parent))

def GoodBefore (t : ℕ) : Prop := ∀ j, (recAt st n j).time < t → ValidRec c j (recAt st n j)

theorem cast_mod (x : ℕ) : ((x % P : ℕ) : R) = (x : R) := ZMod.natCast_mod x P

theorem find_at_sound : ∀ (f t j g ρ : ℕ) (d : Bool), GoodBefore c st n t →
    find_at f st n t j = (g, ρ, d) → c j = (ρ : R) * c g ∧ (d = true → c g = 0)
  | 0, t, j, g, ρ, d, _, h => by
    simp only [find_at, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | f + 1, t, j, g, ρ, d, hg, h => by
    unfold find_at at h
    rcases hr : recAt st n j with ⟨τ, dd, p, r, row, inv, fl⟩
    rw [hr] at h
    simp only at h
    split_ifs at h with h1 h2
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hlt : (recAt st n j).time < t := by rw [hr]; simp only; omega
      have hv := hg j hlt
      rw [hr] at hv
      have hτ : τ ≠ 0 := by omega
      exact ⟨by simp, fun _ => (hv hτ).1 h2⟩
    · rcases hf : find_at f st n t p with ⟨g', ρ', d'⟩
      rw [hf] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hlt : (recAt st n j).time < t := by rw [hr]; simp only; omega
      have hv := hg j hlt
      rw [hr] at hv
      have hτ : τ ≠ 0 := by omega
      have hl := (hv hτ).2 (by simpa using h2)
      obtain ⟨ih1, ih2⟩ := find_at_sound f t p g' ρ' d' hg hf
      refine ⟨?_, ih2⟩
      simp only at hl
      rw [hl, ih1, cast_mod, Nat.cast_mul]
      ring

def sumG (L : List (ℕ × ℕ)) : R := (L.map fun x => (x.2 : R) * c x.1).sum

theorem sumG_addTo (g a : ℕ) : ∀ L : List (ℕ × ℕ), sumG c (addTo g a L) = (a : R) * c g + sumG c L
  | [] => by simp [addTo, sumG]
  | h :: t => by
    unfold addTo
    split_ifs with hg
    · simp only [sumG, List.map_cons, List.sum_cons, cast_mod, Nat.cast_add, hg]
      ring
    · have ih := sumG_addTo g a t
      simp only [sumG, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

theorem sumG_grp (t : ℕ) (hg : GoodBefore c st n t) :
    ∀ (row : Row) (acc : List (ℕ × ℕ)), sumG c (grp st n t row acc) = sumG c acc + dotN c row
  | [], acc => by simp [grp, dotN]
  | e :: row, acc => by
    unfold grp
    rcases hf : find_at 40 st n t e.1 with ⟨g, ρ, d⟩
    obtain ⟨h1, h2⟩ := find_at_sound c st n 40 t e.1 g ρ d hg hf
    simp only
    rw [sumG_grp t hg row]
    simp only [dotN, List.map_cons, List.sum_cons] at ⊢
    split_ifs with hd
    · rw [h1, h2 hd]
      ring
    · rw [sumG_addTo, h1, cast_mod, Nat.cast_mul]
      ring

theorem sumG_filter : ∀ L : List (ℕ × ℕ), sumG c (L.filter (fun x => x.2 != 0)) = sumG c L
  | [] => rfl
  | h :: t => by
    have ih := sumG_filter t
    by_cases h0 : h.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h0])]
      simp only [sumG, List.map_cons, List.sum_cons, h0, Nat.cast_zero, zero_mul, zero_add] at ih ⊢
      exact ih
    · rw [List.filter_cons_of_pos (by simp [h0])]
      simp only [sumG, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

theorem inv_cancel {a i : ℕ} (h : a * i % P = 1) : (a : R) * (i : R) = 1 := by
  have := congrArg (fun x : ℕ => (x : R)) h
  simpa [cast_mod, Nat.cast_mul] using this

theorem neg_cast_mul (a i : ℕ) :
    (((P - 1) * a % P * i % P : ℕ) : R) = -((a : R) * (i : R)) := by
  rw [cast_mod, Nat.cast_mul, cast_mod, Nat.cast_mul, Nat.cast_sub (by norm_num : 1 ≤ P)]
  simp only [ZMod.natCast_self, Nat.cast_one, zero_sub]
  ring

/-- A checked record is valid once all earlier records are valid and its own row vanishes. -/
theorem checkEntry_sound (j : ℕ) (hc : checkEntry st n j = true)
    (hg : GoodBefore c st n (recAt st n j).time) (hrow : dotN c (recAt st n j).row = 0) :
    ValidRec c j (recAt st n j) := by
  unfold checkEntry at hc
  rcases hr : recAt st n j with ⟨τ, dd, p, r, row, inv, fl⟩
  rw [hr] at hc hg hrow
  simp only at hc hg hrow
  intro hτ
  simp only at hτ ⊢
  simp only [hτ, ite_false] at hc
  have hsum : sumG c ((grp st n τ row []).filter (fun x => x.2 != 0)) = 0 := by
    rw [sumG_filter, sumG_grp c st n τ hg, hrow]
    simp [sumG]
  split at hc
  · rename_i g a heq
    rw [heq] at hsum
    simp only [sumG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, hd⟩, hi⟩ := hc
    have hcan := inv_cancel hi
    refine ⟨fun _ => ?_, fun h => by simp [hd] at h⟩
    calc c g = ((a : R) * (inv : R)) * c g := by rw [hcan, one_mul]
      _ = (inv : R) * ((a : R) * c g) := by ring
      _ = 0 := by rw [hsum, mul_zero]
  · rename_i g1 a1 g2 a2 heq
    rw [heq] at hsum
    simp only [sumG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    split_ifs at hc with hf
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨hj, hd⟩, hp⟩, hrr⟩, hi⟩ := hc
      refine ⟨fun h => by simp [hd] at h, fun _ => ?_⟩
      rw [← hj, hrr, hp, neg_cast_mul]
      have hcan := inv_cancel hi
      have e1 : c g1 = (inv : R) * ((a1 : R) * c g1) := by
        calc c g1 = ((a1 : R) * (inv : R)) * c g1 := by rw [hcan, one_mul]
          _ = _ := by ring
      have e2 : (a1 : R) * c g1 = -((a2 : R) * c g2) := by linear_combination hsum
      rw [e1, e2]
      ring
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨hj, hd⟩, hp⟩, hrr⟩, hi⟩ := hc
      refine ⟨fun h => by simp [hd] at h, fun _ => ?_⟩
      rw [← hj, hrr, hp, neg_cast_mul]
      have hcan := inv_cancel hi
      have e1 : c g2 = (inv : R) * ((a2 : R) * c g2) := by
        calc c g2 = ((a2 : R) * (inv : R)) * c g2 := by rw [hcan, one_mul]
          _ = _ := by ring
      have e2 : (a2 : R) * c g2 = -((a1 : R) * c g1) := by linear_combination hsum
      rw [e1, e2]
      ring
  · cases hc

theorem recAt_out (j : ℕ) (hj : ¬ j < n) : recAt st n j = Rec.none := by
  simp [recAt, hj]

/-- All records valid, by induction on time. -/
theorem all_valid (hc : ∀ j < n, checkEntry st n j = true)
    (hrows : ∀ j < n, (recAt st n j).time ≠ 0 → dotN c (recAt st n j).row = 0) :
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
        · exact checkEntry_sound c st n j (hc j hjn) (h ▸ ih) (hrows j hjn hτ)
      · rw [recAt_out st n j hjn]; intro h0; simp [Rec.none] at h0

theorem checkRange_spec (T r0 a : ℕ) : ∀ k, checkRange st n T r0 a k = true →
    ∀ j, a ≤ j → j < a + k → checkEntry st n j = true ∧ finalEntry st n T r0 j = true
  | 0, _, j, h1, h2 => by omega
  | k + 1, h, j, h1, h2 => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨he, hf⟩, hr⟩ := h
    by_cases hj : j = a + k
    · subst hj; exact ⟨he, hf⟩
    · exact checkRange_spec T r0 a k hr j h1 (by omega)

/-- The certificate's conclusion: every solution of the stored rows lies on the line through `r0`. -/
theorem line_of_checks (T r0 : ℕ) (hc : ∀ j < n, checkEntry st n j = true ∧ finalEntry st n T r0 j = true)
    (hrows : ∀ j < n, (recAt st n j).time ≠ 0 → dotN c (recAt st n j).row = 0) :
    ∀ j < n, c j = 0 ∨ c j = ((find_at 40 st n T j).2.1 : R) * c r0 := by
  intro j hj
  have hg := all_valid c st n (fun j hj => (hc j hj).1) hrows T
  rcases hf : find_at 40 st n T j with ⟨g, ρ, d⟩
  obtain ⟨h1, h2⟩ := find_at_sound c st n 40 T j g ρ d hg hf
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

end FCP.SeedStatic
