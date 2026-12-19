import BFSSFixed52HaffPowerSum

/-! FIXED52 W2 step 8 (owner option B): a computable certificate checker for the matrix
moments, and its soundness for every moment functional.

Coefficients live in `ℚ[e₁, e₂, e₃]` as sorted lists `CP`; a triple `Tr = (α, β, γ)` stands
for `α I + β A + γ A²`. `getM` reads table entries for `k ≤ 3` and applies Cayley–Hamilton
(`mom_ch`) for `k ≥ 4`; `rhs` recomputes each entry from `haff_pw`, `tm0`–`tm2` and the trace
relations; `checkAll` asserts that every entry equals its recomputation. All of this is
computable and reduces in the kernel (merging uses fuel, not well-founded recursion).

`checkAll_sound`: if `checkAll tbl = true`, then for every moment functional `F` of
`block K⁻¹` and every entry `((k,i,j,l), t)` of `tbl`,
`MomF F k i j l = evalTr K⁻¹ t`, where `evalTr A (α, β, γ) = α(x) I + β(x) A + γ(x) A²` at
`x = (tr A, e₂ A, det A)`. Soundness needs no property of the fuel or of the ordering. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52MomentChecker

open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52MomentUniqueness FCP.BFSSFixed52GramRecursion
open FCP.BFSSFixed52HaffIdentity FCP.BFSSFixed52HaffPowerSum

abbrev Mono := ℕ × ℕ × ℕ
abbrev CP := List (Mono × ℚ)
abbrev Tr := CP × CP × CP
abbrev Key := ℕ × ℕ × ℕ × ℕ

def monoLt (m n : Mono) : Bool :=
  m.1 < n.1 || (m.1 = n.1 && (m.2.1 < n.2.1 || (m.2.1 = n.2.1 && m.2.2 < n.2.2)))

def cpAddF : ℕ → CP → CP → CP
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | f + 1, (m, a) :: p, (n, b) :: q =>
    if m = n then (if a + b = 0 then cpAddF f p q else (m, a + b) :: cpAddF f p q)
    else if monoLt m n then (m, a) :: cpAddF f p ((n, b) :: q)
    else (n, b) :: cpAddF f ((m, a) :: p) q

def cpAdd (p q : CP) : CP := cpAddF (p.length + q.length) p q
def cpScale (c : ℚ) (p : CP) : CP := if c = 0 then [] else p.map fun t => (t.1, c * t.2)
def cpShift (d : Mono) (p : CP) : CP := p.map fun t => ((t.1.1 + d.1, t.1.2.1 + d.2.1, t.1.2.2 + d.2.2), t.2)

def trAdd (s t : Tr) : Tr := (cpAdd s.1 t.1, cpAdd s.2.1 t.2.1, cpAdd s.2.2 t.2.2)
def trScale (c : ℚ) (t : Tr) : Tr := (cpScale c t.1, cpScale c t.2.1, cpScale c t.2.2)
def trZero : Tr := ([], [], [])
def trLin : List (ℚ × Tr) → Tr
  | [] => trZero
  | (c, t) :: l => trAdd (trScale c t) (trLin l)
/-- `A (α + β A + γ A²)` with `A³ = e₁ A² − e₂ A + e₃`. -/
def trA (t : Tr) : Tr :=
  (cpShift (0, 0, 1) t.2.2, cpAdd t.1 (cpScale (-1) (cpShift (0, 1, 0) t.2.2)),
    cpAdd t.2.1 (cpShift (1, 0, 0) t.2.2))
/-- `tr (α + β A + γ A²) = 3α + e₁ β + (e₁² − 2 e₂) γ`. -/
def trTr (t : Tr) : CP :=
  cpAdd (cpScale 3 t.1) (cpAdd (cpShift (1, 0, 0) t.2.1)
    (cpAdd (cpShift (2, 0, 0) t.2.2) (cpScale (-2) (cpShift (0, 1, 0) t.2.2))))
def scal (p : CP) : Tr := (p, [], [])

def getM (tbl : List (Key × Tr)) : ℕ → ℕ → ℕ → ℕ → Option Tr
  | 0, i, j, l => tbl.lookup (0, i, j, l)
  | 1, i, j, l => tbl.lookup (1, i, j, l)
  | 2, i, j, l => tbl.lookup (2, i, j, l)
  | 3, i, j, l => tbl.lookup (3, i, j, l)
  | k + 4, i, j, l =>
    (getM tbl (k + 3) (i + 1) j l).bind fun a =>
    (getM tbl (k + 2) (i + 2) j l).bind fun b =>
    (getM tbl (k + 2) i (j + 1) l).bind fun c =>
    (getM tbl (k + 1) (i + 3) j l).bind fun d =>
    (getM tbl (k + 1) (i + 1) (j + 1) l).bind fun e =>
    (getM tbl (k + 1) i j (l + 1)).bind fun f =>
    some (trLin [(1, a), (-1/2, b), (1/2, c), (1/6, d), (-1/2, e), (1/3, f)])

/-- `c • M(k,i,j,l)`, skipping the lookup when `c = 0`. -/
def term (tbl : List (Key × Tr)) (c : ℚ) (k i j l : ℕ) : Option Tr :=
  if c = 0 then some trZero else (getM tbl k i j l).map (trScale c)

def tTerm (tbl : List (Key × Tr)) : ℕ → ℕ → ℕ → ℕ → Option Tr
  | 0, _, _, _ => some trZero
  | 1, i, j, l =>
    (getM tbl 1 i j l).bind fun a => (getM tbl 0 (i + 1) j l).bind fun b => some (trAdd a b)
  | 2, i, j, l =>
    (getM tbl 2 i j l).bind fun a => (getM tbl 1 (i + 1) j l).bind fun b =>
    (getM tbl 0 i (j + 1) l).bind fun c => some (trLin [(2, a), (1, b), (1, c)])
  | _ + 3, _, _, _ => none

def rhs (tbl : List (Key × Tr)) : Key → Option Tr
  | (0, 0, 0, 0) => some ([((0, 0, 0), 1)], [], [])
  | (0, i + 1, j, l) => (getM tbl 1 i j l).map fun t => scal (trTr t)
  | (0, 0, j + 1, l) => (getM tbl 2 0 j l).map fun t => scal (trTr t)
  | (0, 0, 0, l + 1) => (getM tbl 3 0 0 l).map fun t => scal (trTr t)
  | (k + 1, i, j, l) =>
    (getM tbl k i j l).bind fun a =>
    (tTerm tbl k i j l).bind fun t =>
    (term tbl (2 * i) (k + 1) (i - 1) j l).bind fun b =>
    (term tbl (4 * j) (k + 2) i (j - 1) l).bind fun c =>
    (term tbl (6 * l) (k + 3) i j (l - 1)).bind fun d =>
    some (trScale (1/2) (trA (trLin [(9, a), (1, t), (1, b), (1, c), (1, d)])))

def isZeroTr (t : Tr) : Bool := t.1.isEmpty && t.2.1.isEmpty && t.2.2.isEmpty

def entryOK (tbl : List (Key × Tr)) (e : Key × Tr) : Bool :=
  match rhs tbl e.1 with
  | some r => isZeroTr (trAdd e.2 (trScale (-1) r))
  | none => false

def checkAll (tbl : List (Key × Tr)) : Bool := tbl.all (entryOK tbl)


/-! ### Soundness -/

noncomputable section

/-- Evaluation of a coefficient list at `x = (x₁, x₂, x₃)`. -/
def evalCP (x : ℝ × ℝ × ℝ) : CP → ℝ
  | [] => 0
  | t :: p => (t.2 : ℝ) * x.1 ^ t.1.1 * x.2.1 ^ t.1.2.1 * x.2.2 ^ t.1.2.2 + evalCP x p

variable (x : ℝ × ℝ × ℝ)

theorem evalCP_append (p q : CP) : evalCP x (p ++ q) = evalCP x p + evalCP x q := by
  induction p with
  | nil => simp [evalCP]
  | cons t p ih =>
    simp only [List.cons_append, evalCP, ih]
    ring

theorem evalCP_cpAddF (f : ℕ) (p q : CP) :
    evalCP x (cpAddF f p q) = evalCP x p + evalCP x q := by
  induction f generalizing p q with
  | zero => exact evalCP_append x p q
  | succ f ih =>
    rcases p with _ | ⟨⟨m, a⟩, p⟩ <;> rcases q with _ | ⟨⟨n, b⟩, q⟩
    · simp [cpAddF, evalCP]
    · simp [cpAddF, evalCP]
    · simp [cpAddF, evalCP]
    · simp only [cpAddF]
      split_ifs with h1 h2 h3
      · subst h1
        have h2' : (a : ℝ) + b = 0 := by exact_mod_cast h2
        rw [ih]
        simp only [evalCP]
        linear_combination -(x.1 ^ m.1 * x.2.1 ^ m.2.1 * x.2.2 ^ m.2.2) * h2'
      · subst h1
        simp only [evalCP, ih]
        push_cast
        ring
      · simp only [evalCP, ih]
        ring
      · simp only [evalCP, ih]
        ring

theorem evalCP_cpAdd (p q : CP) : evalCP x (cpAdd p q) = evalCP x p + evalCP x q :=
  evalCP_cpAddF x _ p q

theorem evalCP_cpScale (c : ℚ) (p : CP) : evalCP x (cpScale c p) = c * evalCP x p := by
  unfold cpScale
  split_ifs with h
  · simp [h, evalCP]
  · induction p with
    | nil => simp [evalCP]
    | cons t p ih =>
      simp only [List.map_cons, evalCP, ih]
      push_cast
      ring

theorem evalCP_cpShift (d : Mono) (p : CP) :
    evalCP x (cpShift d p) = x.1 ^ d.1 * x.2.1 ^ d.2.1 * x.2.2 ^ d.2.2 * evalCP x p := by
  unfold cpShift
  induction p with
  | nil => simp [evalCP]
  | cons t p ih =>
    simp only [List.map_cons, evalCP, ih, pow_add]
    ring

/-- Coordinates `(tr A, e₂ A, det A)`. -/
def xA (A : Mat) : ℝ × ℝ × ℝ := (A.trace, e2 A, A.det)

/-- `α I + β A + γ A²`. -/
def evalTr (A : Mat) (t : Tr) : Mat :=
  evalCP (xA A) t.1 • (1 : Mat) + evalCP (xA A) t.2.1 • A + evalCP (xA A) t.2.2 • A ^ 2

variable (A : Mat)

theorem evalTr_trAdd (s t : Tr) : evalTr A (trAdd s t) = evalTr A s + evalTr A t := by
  simp only [evalTr, trAdd, evalCP_cpAdd, add_smul]
  abel

theorem evalTr_trScale (c : ℚ) (t : Tr) : evalTr A (trScale c t) = (c : ℝ) • evalTr A t := by
  simp only [evalTr, trScale, evalCP_cpScale, smul_add, smul_smul]

theorem evalTr_trZero : evalTr A trZero = 0 := by
  simp [evalTr, trZero, evalCP]

theorem evalTr_trLin (l : List (ℚ × Tr)) :
    evalTr A (trLin l) = (l.map fun p => (p.1 : ℝ) • evalTr A p.2).sum := by
  induction l with
  | nil => simp [trLin, evalTr_trZero]
  | cons p l ih =>
    simp only [trLin, evalTr_trAdd, evalTr_trScale, ih, List.map_cons, List.sum_cons]

theorem evalTr_trA (t : Tr) : evalTr A (trA t) = A * evalTr A t := by
  have h3 : A * A ^ 2 = A ^ 3 := (pow_succ' A 2).symm
  have h2 : A * A = A ^ 2 := (sq A).symm
  simp only [evalTr, trA, evalCP_cpShift, evalCP_cpAdd, evalCP_cpScale, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, h2, h3, ch_elem A, xA]
  simp only [pow_zero, pow_one, one_mul, Rat.cast_neg, Rat.cast_one]
  module

theorem evalCP_trTr (t : Tr) : evalCP (xA A) (trTr t) = (evalTr A t).trace := by
  simp only [trTr, evalCP_cpAdd, evalCP_cpScale, evalCP_cpShift, evalTr, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, trace_sq, xA, smul_eq_mul]
  simp only [Fintype.card_fin, pow_zero, pow_one, one_mul, mul_one]
  push_cast
  ring

theorem evalTr_scal (p : CP) : evalTr A (scal p) = evalCP (xA A) p • (1 : Mat) := by
  simp [evalTr, scal, evalCP]

theorem mem_of_lookup {tbl : List (Key × Tr)} {a : Key} {b : Tr} (h : tbl.lookup a = some b) :
    (a, b) ∈ tbl := by
  induction tbl with
  | nil => simp [List.lookup] at h
  | cons p tbl ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hb : (a == k) = false := by simpa using hk
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Gram weight and induction rank of a key. -/
def wt (k i j l : ℕ) : ℕ := k + i + 2 * j + 3 * l

/-- `1` for scalar keys (`k = 0`), else `0`. -/
def zflag : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

def rank (e : Key) : ℕ := 2 * wt e.1 e.2.1 e.2.2.1 e.2.2.2 + zflag e.1

theorem getM_zero (tbl : List (Key × Tr)) (i j l : ℕ) :
    getM tbl 0 i j l = tbl.lookup (0, i, j, l) := rfl
theorem getM_one (tbl : List (Key × Tr)) (i j l : ℕ) :
    getM tbl 1 i j l = tbl.lookup (1, i, j, l) := rfl
theorem getM_two (tbl : List (Key × Tr)) (i j l : ℕ) :
    getM tbl 2 i j l = tbl.lookup (2, i, j, l) := rfl
theorem getM_three (tbl : List (Key × Tr)) (i j l : ℕ) :
    getM tbl 3 i j l = tbl.lookup (3, i, j, l) := rfl

theorem zflag_le (n : ℕ) : zflag n ≤ 1 := by
  cases n <;> simp [zflag]

theorem getM_four (tbl : List (Key × Tr)) (k i j l : ℕ) :
    getM tbl (k + 4) i j l =
      (getM tbl (k + 3) (i + 1) j l).bind fun a =>
      (getM tbl (k + 2) (i + 2) j l).bind fun b =>
      (getM tbl (k + 2) i (j + 1) l).bind fun c =>
      (getM tbl (k + 1) (i + 3) j l).bind fun d =>
      (getM tbl (k + 1) (i + 1) (j + 1) l).bind fun e =>
      (getM tbl (k + 1) i j (l + 1)).bind fun f =>
      some (trLin [(1, a), (-1/2, b), (1/2, c), (1/6, d), (-1/2, e), (1/3, f)]) := rfl

variable {K : Mat} {F : Poly → ℝ}

/-- All table entries of rank below `r` are correct. -/
def Good (F : Poly → ℝ) (K : Mat) (tbl : List (Key × Tr)) (r : ℕ) : Prop :=
  ∀ e ∈ tbl, rank e.1 < r → MomF F e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 = evalTr K⁻¹ e.2

theorem getM_sound (hF : IsMomentFunctional (block K⁻¹) F) {tbl : List (Key × Tr)} {r : ℕ}
    (hG : Good F K tbl r) :
    ∀ k i j l t, getM tbl k i j l = some t → rank (k, i, j, l) < r →
      MomF F k i j l = evalTr K⁻¹ t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i j l t h hr
    match k, ih, h, hr with
    | 0, _, h, hr => rw [getM_zero] at h; exact hG ((0, i, j, l), t) (mem_of_lookup h) hr
    | 1, _, h, hr => rw [getM_one] at h; exact hG ((1, i, j, l), t) (mem_of_lookup h) hr
    | 2, _, h, hr => rw [getM_two] at h; exact hG ((2, i, j, l), t) (mem_of_lookup h) hr
    | 3, _, h, hr => rw [getM_three] at h; exact hG ((3, i, j, l), t) (mem_of_lookup h) hr
    | k + 4, ih, h, hr =>
      simp only [getM_four, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, rfl⟩ := h
      have hr' : 2 * wt (k + 4) i j l < r := by simpa [rank, zflag] using hr
      have ra := ih _ (by omega) _ _ _ _ ha (by simp only [rank, wt, zflag] at hr' ⊢; omega)
      have rb := ih _ (by omega) _ _ _ _ hb (by simp only [rank, wt, zflag] at hr' ⊢; omega)
      have rc := ih _ (by omega) _ _ _ _ hc (by simp only [rank, wt, zflag] at hr' ⊢; omega)
      have rd := ih _ (by omega) _ _ _ _ hd (by simp only [rank, wt, zflag] at hr' ⊢; omega)
      have re := ih _ (by omega) _ _ _ _ he (by simp only [rank, wt, zflag] at hr' ⊢; omega)
      have rf := ih _ (by omega) _ _ _ _ hf (by simp only [rank, wt, zflag] at hr' ⊢; omega)
      simp only [evalTr_trLin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ← ra, ← rb, ← rc, ← rd, ← re, ← rf]
      ext p q
      have hch := mom_ch hF (k + 1) i j l p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      push_cast
      linarith

theorem term_sound (hF : IsMomentFunctional (block K⁻¹) F) {tbl : List (Key × Tr)} {r : ℕ}
    (hG : Good F K tbl r) (c : ℚ) (k i j l : ℕ) (t : Tr) (h : term tbl c k i j l = some t)
    (hr : c ≠ 0 → rank (k, i, j, l) < r) :
    (c : ℝ) • MomF F k i j l = evalTr K⁻¹ t := by
  unfold term at h
  split_ifs at h with hc
  · simp only [Option.some.injEq] at h
    subst h
    simp [hc, evalTr_trZero]
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [evalTr_trScale, getM_sound hF hG _ _ _ _ _ ha (hr hc)]

/-- Moments of `T_k`, `TF k w = (F ((Tm k) b e * pw w))_(b,e)`. -/
def TF (F : Poly → ℝ) (k i j l : ℕ) : Mat := Matrix.of fun b e => F (Tm k b e * pw i j l)

theorem tTerm_sound (hF : IsMomentFunctional (block K⁻¹) F) {tbl : List (Key × Tr)} {r : ℕ}
    (hG : Good F K tbl r) (k i j l : ℕ) (t : Tr) (h : tTerm tbl k i j l = some t)
    (hr : 2 * wt (k + 1) i j l ≤ r) :
    TF F k i j l = evalTr K⁻¹ t := by
  match k, h, hr with
  | 0, h, _ =>
    simp only [tTerm, Option.some.injEq] at h
    subst h
    ext b e
    simp [TF, tm0 hF, evalTr_trZero]
  | 1, h, hr =>
    simp only [tTerm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have ra := getM_sound hF hG _ _ _ _ _ ha (by simp only [rank, wt, zflag] at hr ⊢; omega)
    have rb := getM_sound hF hG _ _ _ _ _ hb (by simp only [rank, wt, zflag] at hr ⊢; omega)
    rw [evalTr_trAdd, ← ra, ← rb]
    ext p q
    simp only [TF, Matrix.of_apply, tm1 hF, Matrix.add_apply]
  | 2, h, hr =>
    simp only [tTerm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    have ra := getM_sound hF hG _ _ _ _ _ ha (by simp only [rank, wt, zflag] at hr ⊢; omega)
    have rb := getM_sound hF hG _ _ _ _ _ hb (by simp only [rank, wt, zflag] at hr ⊢; omega)
    have rc := getM_sound hF hG _ _ _ _ _ hc (by simp only [rank, wt, zflag] at hr ⊢; omega)
    simp only [evalTr_trLin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ← ra, ← rb, ← rc]
    ext p q
    simp only [TF, Matrix.of_apply, tm2 hF, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply]
    push_cast
    ring
  | _ + 3, h, _ => simp [tTerm] at h

theorem rhs_sound (hF : IsMomentFunctional (block K⁻¹) F) {tbl : List (Key × Tr)}
    (key : Key) (t : Tr) (h : rhs tbl key = some t) (hG : Good F K tbl (rank key)) :
    MomF F key.1 key.2.1 key.2.2.1 key.2.2.2 = evalTr K⁻¹ t := by
  obtain ⟨k, i, j, l⟩ := key
  dsimp only
  match k, i, j, l, h, hG with
  | 0, 0, 0, 0, h, _ =>
    simp only [rhs, Option.some.injEq] at h
    subst h
    rw [mom_zero hF]
    simp [pw, hF.one, evalTr, evalCP]
  | 0, i + 1, j, l, h, hG =>
    simp only [rhs, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [mom_zero hF, evalTr_scal, evalCP_trTr, scalar_s hF,
      getM_sound hF hG _ _ _ _ _ ha (by simp only [rank, wt, zflag]; omega)]
  | 0, 0, j + 1, l, h, hG =>
    simp only [rhs, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [mom_zero hF, evalTr_scal, evalCP_trTr, scalar_p2 hF,
      getM_sound hF hG _ _ _ _ _ ha (by simp only [rank, wt, zflag]; omega)]
  | 0, 0, 0, l + 1, h, hG =>
    simp only [rhs, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [mom_zero hF, evalTr_scal, evalCP_trTr, scalar_p3 hF,
      getM_sound hF hG _ _ _ _ _ ha (by simp only [rank, wt, zflag]; omega)]
  | k + 1, i, j, l, h, hG =>
    simp only [rhs, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, tt, htt, b, hb, c, hc, d, hd, rfl⟩ := h
    have hrk : rank (k + 1, i, j, l) = 2 * wt (k + 1) i j l := by simp [rank, zflag]
    rw [hrk] at hG
    have ra := getM_sound hF hG _ _ _ _ _ ha (by
      have := zflag_le k
      simp only [rank, wt]; omega)
    have rt := tTerm_sound hF hG _ _ _ _ _ htt le_rfl
    have rb := term_sound hF hG _ _ _ _ _ _ hb (fun hc => by
      have : i ≠ 0 := by rintro rfl; simp at hc
      simp only [rank, wt, zflag]; omega)
    have rc := term_sound hF hG _ _ _ _ _ _ hc (fun hc => by
      have : j ≠ 0 := by rintro rfl; simp at hc
      simp only [rank, wt, zflag]; omega)
    have rd := term_sound hF hG _ _ _ _ _ _ hd (fun hc => by
      have : l ≠ 0 := by rintro rfl; simp at hc
      simp only [rank, wt, zflag]; omega)
    simp only [evalTr_trScale, evalTr_trA, evalTr_trLin, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ← ra, ← rt, ← rb, ← rc, ← rd]
    ext p q
    rw [haff_pw hF]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul, TF, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- Soundness of the certificate checker. -/
theorem checkAll_sound (hF : IsMomentFunctional (block K⁻¹) F) {tbl : List (Key × Tr)}
    (hc : checkAll tbl = true) :
    ∀ e ∈ tbl, MomF F e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 = evalTr K⁻¹ e.2 := by
  have hall : ∀ n, Good F K tbl n := by
    intro n
    induction n with
    | zero => intro e _ h; omega
    | succ n ih =>
      intro e he hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | hr
      · exact ih e he hr
      · have hok := List.all_eq_true.mp hc e he
        unfold entryOK at hok
        split at hok
        · rename_i r hrhs
          have hz := rhs_sound hF e.1 r hrhs (hr ▸ ih)
          have h0 : evalTr K⁻¹ (trAdd e.2 (trScale (-1) r)) = 0 := by
            simp only [isZeroTr, Bool.and_eq_true, List.isEmpty_iff] at hok
            obtain ⟨⟨h1, h2⟩, h3⟩ := hok
            simp only [evalTr, h1, h2, h3, evalCP, zero_smul, add_zero]
          rw [evalTr_trAdd, evalTr_trScale] at h0
          rw [hz]
          push_cast at h0
          have := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
          exact this.symm
        · simp at hok
  intro e he
  exact hall (rank e.1 + 1) e he (Nat.lt_succ_self _)

#print axioms checkAll_sound

end

end FCP.BFSSFixed52MomentChecker
