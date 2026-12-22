import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! LOCAL PILOT (not staged, not qualified). Reflective checker for elimination certificates.

A fact is a sparse linear form `f` over `ZMod P` (P = 2147483497) together with a certificate that
`f = alpha • row + Σ μ_i • f_i`, where `row` is one of the given equations and the `f_i` are earlier
facts. `checkAux_sound` shows, once and for all, that if every given row vanishes on `c` then every
certified fact vanishes on `c`. A concrete certificate is then checked by kernel evaluation
(`decide +kernel`) of `checkAux`, with no `native_decide`.

This is only the F_p elimination layer. It does not identify the rows with Lean's rotation and
colour generators, and it does not lift the F_p conclusion to ℂ. -/
set_option autoImplicit false

namespace FCP.SeedElim

abbrev P : ℕ := 2147483497
abbrev R := ZMod P
abbrev Vec := List (ℕ × R)

def dot (c : ℕ → R) (v : Vec) : R := (v.map fun e => e.2 * c e.1).sum

def scale (a : R) (v : Vec) : Vec := v.map fun e => (e.1, a * e.2)

/-- Accumulating insertion: at most one entry per index, zero entries removed. -/
def ins (e : ℕ × R) : Vec → Vec
  | [] => if e.2 = 0 then [] else [e]
  | f :: v =>
    if e.1 = f.1 then (if e.2 + f.2 = 0 then v else (f.1, e.2 + f.2) :: v)
    else f :: ins e v

def norm (L : Vec) : Vec := L.foldr ins []

/-- Persistent store keyed by positive naturals (binary trie on the bits of the key). -/
inductive BT where
  | nil : BT
  | node : Vec → BT → BT → BT

def get : BT → ℕ → Vec
  | .nil, _ => []
  | .node v l r, k => if k ≤ 1 then v else if k % 2 = 0 then get l (k / 2) else get r (k / 2)

def set : ℕ → BT → ℕ → Vec → BT
  | 0, t, _, _ => t
  | fuel + 1, t, k, w =>
    match t with
    | .nil =>
      if k ≤ 1 then .node w .nil .nil
      else if k % 2 = 0 then .node [] (set fuel .nil (k / 2) w) .nil
      else .node [] .nil (set fuel .nil (k / 2) w)
    | .node v l r =>
      if k ≤ 1 then .node w l r
      else if k % 2 = 0 then .node v (set fuel l (k / 2) w) r
      else .node v l (set fuel r (k / 2) w)

structure Step where
  alpha : R
  row : Vec
  uses : List (ℕ × R)
  fact : Vec

def combo (store : BT) (s : Step) : Vec :=
  scale s.alpha s.row ++ (s.uses.flatMap fun u => scale u.2 (get store (u.1 + 1))) ++
    scale (-1) s.fact

/-- Fact number `t` (from 0) is stored under key `t + 1`. -/
def checkAux : ℕ → BT → List Step → Bool
  | _, _, [] => true
  | t, store, s :: ss =>
    (norm (combo store s)).isEmpty && checkAux (t + 1) (set 24 store (t + 1) s.fact) ss

section Soundness
variable (c : ℕ → R)

theorem dot_nil : dot c [] = 0 := rfl

theorem dot_cons (e : ℕ × R) (v : Vec) : dot c (e :: v) = e.2 * c e.1 + dot c v := by
  simp [dot]

theorem dot_append (a b : Vec) : dot c (a ++ b) = dot c a + dot c b := by
  simp [dot]

theorem dot_scale (a : R) (v : Vec) : dot c (scale a v) = a * dot c v := by
  induction v with
  | nil => simp [scale, dot]
  | cons e v ih =>
    have h : scale a (e :: v) = (e.1, a * e.2) :: scale a v := rfl
    rw [h, dot_cons, dot_cons, ih]
    ring

theorem dot_flatMap {α : Type} (l : List α) (f : α → Vec) :
    dot c (l.flatMap f) = (l.map fun u => dot c (f u)).sum := by
  induction l with
  | nil => rfl
  | cons u l ih => simp only [List.flatMap_cons, dot_append, ih, List.map_cons, List.sum_cons]

theorem dot_ins (e : ℕ × R) (v : Vec) : dot c (ins e v) = e.2 * c e.1 + dot c v := by
  induction v with
  | nil =>
    unfold ins
    split_ifs with h
    · simp [dot, h]
    · simp [dot]
  | cons f v ih =>
    unfold ins
    split_ifs with h1 h2
    · rw [dot_cons, h1]
      have h3 : e.2 = -f.2 := eq_neg_of_add_eq_zero_left h2
      rw [h3]
      ring
    · rw [dot_cons, dot_cons, h1]
      ring
    · rw [dot_cons, dot_cons, ih]
      ring

theorem dot_norm (L : Vec) : dot c (norm L) = dot c L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    show dot c (ins e (norm L)) = _
    rw [dot_ins, ih, dot_cons]

def Good : BT → Prop
  | .nil => True
  | .node v l r => dot c v = 0 ∧ Good l ∧ Good r

theorem get_good : ∀ (t : BT) (k : ℕ), Good c t → dot c (get t k) = 0
  | .nil, _, _ => rfl
  | .node v l r, k, ⟨hv, hl, hr⟩ => by
    unfold get
    split_ifs
    · exact hv
    · exact get_good l _ hl
    · exact get_good r _ hr

theorem set_good : ∀ (fuel : ℕ) (t : BT) (k : ℕ) (w : Vec),
    Good c t → dot c w = 0 → Good c (set fuel t k w)
  | 0, t, _, _, ht, _ => ht
  | fuel + 1, .nil, k, w, _, hw => by
    unfold set
    split_ifs
    · exact ⟨hw, trivial, trivial⟩
    · exact ⟨rfl, set_good fuel .nil _ w trivial hw, trivial⟩
    · exact ⟨rfl, trivial, set_good fuel .nil _ w trivial hw⟩
  | fuel + 1, .node v l r, k, w, ⟨hv, hl, hr⟩, hw => by
    unfold set
    split_ifs
    · exact ⟨hw, hl, hr⟩
    · exact ⟨hv, set_good fuel l _ w hl hw, hr⟩
    · exact ⟨hv, hl, set_good fuel r _ w hr hw⟩

theorem combo_dot (store : BT) (s : Step) (hs : Good c store) (hrow : dot c s.row = 0) :
    dot c (combo store s) = -dot c s.fact := by
  unfold combo
  rw [dot_append, dot_append, dot_scale, dot_scale, dot_flatMap, hrow]
  have h0 : (s.uses.map fun u => dot c (scale u.2 (get store (u.1 + 1)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    rw [dot_scale, get_good c store _ hs, mul_zero]
  rw [h0]
  ring

theorem checkAux_sound : ∀ (steps : List Step) (t : ℕ) (store : BT), Good c store →
    (∀ s ∈ steps, dot c s.row = 0) → checkAux t store steps = true →
    ∀ s ∈ steps, dot c s.fact = 0
  | [], _, _, _, _, _ => by simp
  | s :: ss, t, store, hs, hrows, hcheck => by
    unfold checkAux at hcheck
    rw [Bool.and_eq_true] at hcheck
    obtain ⟨h1, h2⟩ := hcheck
    have hnorm : norm (combo store s) = [] := List.isEmpty_iff.mp h1
    have hrow : dot c s.row = 0 := hrows s List.mem_cons_self
    have hfact : dot c s.fact = 0 := by
      have h := combo_dot c store s hs hrow
      rw [← dot_norm, hnorm, dot_nil] at h
      exact neg_eq_zero.mp h.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hfact
    · exact checkAux_sound ss (t + 1) (set 24 store (t + 1) s.fact)
        (set_good c 24 store (t + 1) s.fact hs hfact)
        (fun y hy => hrows y (List.mem_cons_of_mem s hy)) h2 x hx

/-- Soundness of a whole certificate checked from an empty store. -/
theorem check_sound (steps : List Step) (hcheck : checkAux 0 .nil steps = true)
    (hrows : ∀ s ∈ steps, dot c s.row = 0) : ∀ s ∈ steps, dot c s.fact = 0 :=
  checkAux_sound c steps 0 .nil trivial hrows hcheck

end Soundness

#print axioms check_sound

end FCP.SeedElim
