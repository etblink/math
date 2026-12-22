import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! LOCAL CANDIDATE (not staged, not qualified). Verified union-find checker for F_p elimination certificates.

Data: rows are sparse lists `(unknown, residue)`; a step is `(row, inv, flip)`. The checker keeps a union-find
state in a persistent binary trie. Each stored record carries its own unknown, so soundness needs no reasoning
about trie positions:
* `link j p r` means `c j = r * c p`;
* `dead j` means `c j = 0`.

A row is grouped by live root. With one nonzero group the root is killed (its coefficient times `inv` must be
1). With two nonzero groups, one root is linked to the other. `check_sound` proves, for every
`c : ℕ → ZMod P`: if all certificate rows vanish on `c`, then every unknown `j < n` that resolves to a live
root resolves to the declared root `R`, with `c j = ρ_j * c R`, and every unknown that resolves to a dead
root has `c j = 0`.

Arithmetic is on naturals mod `P` (GMP-backed in the kernel). The semantics are over `ZMod P` through casts.
No primality of `P` is used: inverses are supplied and checked. -/
set_option autoImplicit false

namespace FCP.SeedUF

abbrev P : ℕ := 2147483497
abbrev R := ZMod P
abbrev Row := List (ℕ × ℕ)

def dotN (c : ℕ → R) (r : Row) : R := (r.map fun e => (e.2 : R) * c e.1).sum

inductive Info where
  | link : ℕ → ℕ → ℕ → Info
  | dead : ℕ → Info

inductive BT where
  | nil : BT
  | node : Option Info → BT → BT → BT

def get : BT → ℕ → Option Info
  | .nil, _ => none
  | .node v l r, k => if k ≤ 1 then v else if k % 2 = 0 then get l (k / 2) else get r (k / 2)

def set : ℕ → BT → ℕ → Info → BT
  | 0, t, _, _ => t
  | fuel + 1, t, k, w =>
    match t with
    | .nil =>
      if k ≤ 1 then .node (some w) .nil .nil
      else if k % 2 = 0 then .node none (set fuel .nil (k / 2) w) .nil
      else .node none .nil (set fuel .nil (k / 2) w)
    | .node v l r =>
      if k ≤ 1 then .node (some w) l r
      else if k % 2 = 0 then .node v (set fuel l (k / 2) w) r
      else .node v l (set fuel r (k / 2) w)

/-- `find f s j = (g, ρ, d)`: `c j = ρ * c g`, and if `d` then `c g = 0`. -/
def find : ℕ → BT → ℕ → ℕ × ℕ × Bool
  | 0, _, j => (j, 1, false)
  | f + 1, s, j =>
    match get s (j + 1) with
    | some (.link j' p r) =>
      if j' = j then
        match find f s p with
        | (g, ρ, d) => (g, r * ρ % P, d)
      else (j, 1, false)
    | some (.dead j') => if j' = j then (j, 1, true) else (j, 1, false)
    | none => (j, 1, false)

def addTo (g a : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(g, a % P)]
  | h :: t => if g = h.1 then (h.1, (a + h.2) % P) :: t else h :: addTo g a t

def grp (s : BT) : Row → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | e :: r, acc =>
    match find 40 s e.1 with
    | (g, ρ, d) => grp s r (if d then acc else addTo g (e.2 * ρ % P) acc)

structure Step where
  row : Row
  inv : ℕ
  flip : Bool

/-- Apply one step; `none` means the step is rejected. -/
def apply (s : BT) (st : Step) : Option BT :=
  match (grp s st.row []).filter (fun x => x.2 != 0) with
  | [(g, a)] => if a * st.inv % P = 1 then some (set 40 s (g + 1) (.dead g)) else none
  | [(g1, a1), (g2, a2)] =>
    if st.flip then
      if a1 * st.inv % P = 1 then some (set 40 s (g1 + 1) (.link g1 g2 ((P - 1) * a2 % P * st.inv % P)))
      else none
    else
      if a2 * st.inv % P = 1 then some (set 40 s (g2 + 1) (.link g2 g1 ((P - 1) * a1 % P * st.inv % P)))
      else none
  | _ => none

def run : BT → List Step → Option BT
  | s, [] => some s
  | s, st :: sts => match apply s st with
    | some s' => run s' sts
    | none => none

/-- Every unknown below `n` resolves either to a dead root or to the declared root `r0`. -/
def finalOK (s : BT) (r0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (match find 40 s k with | (g, _, d) => d || g == r0) && finalOK s r0 k

def check (steps : List Step) (n r0 : ℕ) : Bool :=
  match run .nil steps with
  | some s => finalOK s r0 n
  | none => false

/-! Compact encoding (bounded elaboration memory). A step is packed little-endian as
`flip (1 bit) | inv (31) | len (4) | len × (unknown (17) | residue (31))`; a chunk is the concatenation of its
steps, and decoding stops at the first zero tail (every step has `inv ≥ 1`, so it is nonzero). -/
def decEntries : ℕ → ℕ → Row × ℕ
  | 0, x => ([], x)
  | m + 1, x =>
    match decEntries m (x >>> 48) with
    | (row, rest) => ((x % 2 ^ 17, (x >>> 17) % 2 ^ 31) :: row, rest)

def decSteps : ℕ → ℕ → List Step
  | 0, _ => []
  | f + 1, x =>
    if x = 0 then [] else
      match decEntries ((x >>> 32) % 16) (x >>> 36) with
      | (row, rest) => ⟨row, (x >>> 1) % 2 ^ 31, x % 2 = 1⟩ :: decSteps f rest

/-- One literal per step: decoding never touches large intermediate numbers (the kernel caches every
intermediate value, so chunk-sized literals cost memory proportional to chunk size times field count). -/
def decStep (x : ℕ) : Step :=
  ⟨(decEntries ((x >>> 32) % 16) (x >>> 36)).1, (x >>> 1) % 2 ^ 31, x % 2 = 1⟩

section Soundness
variable (c : ℕ → R)

def Valid : Info → Prop
  | .link j p r => c j = (r : R) * c p
  | .dead j => c j = 0

def Good : BT → Prop
  | .nil => True
  | .node v l r => (∀ w, v = some w → Valid c w) ∧ Good l ∧ Good r

theorem get_good : ∀ (t : BT) (k : ℕ) (w : Info), Good c t → get t k = some w → Valid c w
  | .nil, _, _, _, h => by simp [get] at h
  | .node v l r, k, w, ⟨hv, hl, hr⟩, h => by
    unfold get at h
    split_ifs at h
    · exact hv w h
    · exact get_good l _ w hl h
    · exact get_good r _ w hr h

theorem set_good : ∀ (fuel : ℕ) (t : BT) (k : ℕ) (w : Info),
    Good c t → Valid c w → Good c (set fuel t k w)
  | 0, t, _, _, ht, _ => ht
  | fuel + 1, .nil, k, w, _, hw => by
    unfold set
    split_ifs
    · exact ⟨(fun u hu => by cases hu; exact hw), trivial, trivial⟩
    · exact ⟨(fun u hu => by cases hu), set_good fuel .nil _ w trivial hw, trivial⟩
    · exact ⟨(fun u hu => by cases hu), trivial, set_good fuel .nil _ w trivial hw⟩
  | fuel + 1, .node v l r, k, w, ⟨hv, hl, hr⟩, hw => by
    unfold set
    split_ifs
    · exact ⟨(fun u hu => by cases hu; exact hw), hl, hr⟩
    · exact ⟨hv, set_good fuel l _ w hl hw, hr⟩
    · exact ⟨hv, hl, set_good fuel r _ w hr hw⟩

theorem cast_mod (x : ℕ) : ((x % P : ℕ) : R) = (x : R) := ZMod.natCast_mod x P

theorem find_sound : ∀ (f : ℕ) (s : BT) (j g ρ : ℕ) (d : Bool), Good c s → find f s j = (g, ρ, d) →
    c j = (ρ : R) * c g ∧ (d = true → c g = 0)
  | 0, s, j, g, ρ, d, _, h => by
    simp only [find, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | f + 1, s, j, g, ρ, d, hs, h => by
    unfold find at h
    split at h
    · rename_i j' p r hget
      split_ifs at h with hj
      · subst hj
        have hv := get_good c s _ _ hs hget
        simp only [Valid] at hv
        rcases hf : find f s p with ⟨g', ρ', d'⟩
        rw [hf] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨ih1, ih2⟩ := find_sound f s p g' ρ' d' hs hf
        refine ⟨?_, ih2⟩
        rw [hv, ih1, cast_mod, Nat.cast_mul]
        ring
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
    · rename_i j' hget
      split_ifs at h with hj
      · subst hj
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hv := get_good c s _ _ hs hget
        simp only [Valid] at hv
        exact ⟨by simp, fun _ => hv⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp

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

theorem sumG_grp (s : BT) (hs : Good c s) :
    ∀ (row : Row) (acc : List (ℕ × ℕ)), sumG c (grp s row acc) = sumG c acc + dotN c row
  | [], acc => by simp [grp, dotN]
  | e :: row, acc => by
    unfold grp
    rcases hf : find 40 s e.1 with ⟨g, ρ, d⟩
    obtain ⟨h1, h2⟩ := find_sound c 40 s e.1 g ρ d hs hf
    simp only
    rw [sumG_grp s hs row]
    simp only [dotN, List.map_cons, List.sum_cons] at ⊢
    split_ifs with hd
    · have hz := h2 hd
      rw [h1, hz]
      ring
    · rw [sumG_addTo, h1, cast_mod, Nat.cast_mul]
      ring

theorem sumG_filter : ∀ L : List (ℕ × ℕ), sumG c (L.filter (fun x => x.2 != 0)) = sumG c L
  | [] => rfl
  | h :: t => by
    have ih := sumG_filter t
    by_cases h0 : h.2 = 0
    · have : (h.2 != 0) = false := by simp [h0]
      rw [List.filter_cons_of_neg (by simp [h0])]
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

theorem apply_sound (s : BT) (st : Step) (s' : BT) (hs : Good c s) (hrow : dotN c st.row = 0)
    (h : apply s st = some s') : Good c s' := by
  have hsum : sumG c ((grp s st.row []).filter (fun x => x.2 != 0)) = 0 := by
    rw [sumG_filter, sumG_grp c s hs, hrow]
    simp [sumG]
  unfold apply at h
  split at h
  · rename_i g a heq
    rw [heq] at hsum
    split_ifs at h with hi
    cases h
    apply set_good c 40 s _ _ hs
    simp only [Valid]
    simp only [sumG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    have hc := inv_cancel hi
    calc c g = ((a : R) * (st.inv : R)) * c g := by rw [hc, one_mul]
      _ = (st.inv : R) * ((a : R) * c g) := by ring
      _ = 0 := by rw [hsum, mul_zero]
  · rename_i g1 a1 g2 a2 heq
    rw [heq] at hsum
    simp only [sumG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    split_ifs at h with hf hi hi
    · cases h
      apply set_good c 40 s _ _ hs
      simp only [Valid]
      rw [neg_cast_mul]
      have hc := inv_cancel hi
      have e1 : c g1 = (st.inv : R) * ((a1 : R) * c g1) := by
        calc c g1 = ((a1 : R) * (st.inv : R)) * c g1 := by rw [hc, one_mul]
          _ = _ := by ring
      have e2 : (a1 : R) * c g1 = -((a2 : R) * c g2) := by linear_combination hsum
      rw [e1, e2]
      ring
    · cases h
      apply set_good c 40 s _ _ hs
      simp only [Valid]
      rw [neg_cast_mul]
      have hc := inv_cancel hi
      have e1 : c g2 = (st.inv : R) * ((a2 : R) * c g2) := by
        calc c g2 = ((a2 : R) * (st.inv : R)) * c g2 := by rw [hc, one_mul]
          _ = _ := by ring
      have e2 : (a2 : R) * c g2 = -((a1 : R) * c g1) := by linear_combination hsum
      rw [e1, e2]
      ring
  · cases h

theorem run_sound : ∀ (steps : List Step) (s s' : BT), Good c s →
    (∀ st ∈ steps, dotN c st.row = 0) → run s steps = some s' → Good c s'
  | [], s, s', hs, _, h => by simp [run] at h; exact h ▸ hs
  | st :: sts, s, s', hs, hrows, h => by
    unfold run at h
    split at h
    · rename_i s1 h1
      exact run_sound sts s1 s' (apply_sound c s st s1 hs (hrows st List.mem_cons_self) h1)
        (fun x hx => hrows x (List.mem_cons_of_mem st hx)) h
    · cases h

theorem finalOK_spec (s : BT) (r0 : ℕ) : ∀ n, finalOK s r0 n = true → ∀ j < n,
    (find 40 s j).2.2 = true ∨ (find 40 s j).1 = r0
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    unfold finalOK at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact finalOK_spec s r0 n h.2 j hj
    · have := h.1
      rcases hf : find 40 s j with ⟨g, ρ, d⟩
      rw [hf] at this
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      simpa [hf] using this

/-- Soundness: every solution of the certificate rows lies on the line through the declared root. -/
theorem check_sound (steps : List Step) (n r0 : ℕ) (hc : check steps n r0 = true)
    (hrows : ∀ st ∈ steps, dotN c st.row = 0) :
    ∃ s : BT, ∀ j < n, (c j = 0) ∨ (c j = ((find 40 s j).2.1 : R) * c r0) := by
  unfold check at hc
  split at hc
  · rename_i s hs
    refine ⟨s, fun j hj => ?_⟩
    have hg := run_sound c steps .nil s trivial hrows hs
    rcases hf : find 40 s j with ⟨g, ρ, d⟩
    obtain ⟨h1, h2⟩ := find_sound c 40 s j g ρ d hg hf
    have hfin := finalOK_spec s r0 n hc j hj
    rw [hf] at hfin
    rcases hfin with hd | hr
    · left; rw [h1, h2 hd, mul_zero]
    · right; simp only at hr; rw [h1, hr]
  · cases hc

end Soundness

#print axioms check_sound

end FCP.SeedUF
