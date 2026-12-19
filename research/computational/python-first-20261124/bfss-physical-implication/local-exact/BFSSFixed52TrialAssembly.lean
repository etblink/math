import BFSSFixed52Assembly
import BFSSFixed52TrialRows

/-! FIXED52 section-pair assembly rule (owner option B), transcribing the assembly of the pinned
determinant-MGF audit (`audit_mgf_integral.py`, blob `33ad0c17`) into computable Lean.

For every ordered pair of the 16 sections `(left, right)` with width indices `w₁, w₂`:

* `mass` rows → mass, scalar;
* `mass` rows, factor ½, kind `BA`, Gram power + 1 → common;
* `mass` rows, exponent shift `u → u+1`, scalar → common;
* `y` rows, scalar → common; `tau` rows, factor ½, scalar → common;
* `nu` rows, factor −½, kind `A` → common; `nu` rows of the swapped pair, factor −½, kind `B` →
  common;
* `t` rows, factor ⅛, kind `B` → aux; `beta` and `v` rows, factor −⅛, scalar → aux,

where *common* feeds H with the row's exponents and aux with `s → s+1`. Families `mass, y, v,
tau` are stored once per unordered pair (sorted). The audit kinds expand, with widths
`a = a(w₁), b, c = a(w₂), h = (a−b)/2, k = (c−b)/2`, as `A = a·trace − 2h·uu`,
`B = c·trace − 2k·vv`, `BA = ac·trace − 2hc·uu − 2ka·vv + 4hk·uvt`.

`contribs` returns the three contribution lists (mass, H, aux) or `none` if a record is missing. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52TrialAssembly

open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialRows FCP.BFSSFixed52OrientationBridge

/-- Widths `(a, b)` of a width index. -/
def wd (i : ℕ) : ℚ × ℚ := widths.getD i (0, 0)

def secLe (l r : Sec) : Bool := l.1 < r.1 || (l.1 = r.1 && l.2 ≤ r.2)

/-- Rows of a family for an ordered section pair (sorted for the symmetric families). -/
def rowsOf (recs : List ((Sec × Sec) × List Row)) (sym : Bool) (l r : Sec) : Option (List Row) :=
  recs.lookup (if sym && !secLe l r then (r, l) else (l, r))

inductive Tag
  | scalar | A | B | BA

/-- Expansion of an audit kind into Lean contraction kinds with width factors. -/
def expand (tag : Tag) (w₁ w₂ : ℕ) : List (ℚ × Kind) :=
  let a := (wd w₁).1
  let b := (wd w₁).2
  let c := (wd w₂).1
  let h := (a - b) / 2
  let k := (c - b) / 2
  match tag with
  | .scalar => [(1, .scalar)]
  | .A => [(a, .trace), (-2 * h, .uu)]
  | .B => [(c, .trace), (-2 * k, .vv)]
  | .BA => [(a * c, .trace), (-2 * h * c, .uu), (-2 * k * a, .vv), (4 * h * k, .uvt)]

inductive Tgt
  | mass | common | aux

/-- Three contribution lists: mass, H, aux. -/
abbrev C3 := List (ℚ × RKey) × List (ℚ × RKey) × List (ℚ × RKey)

def addE (e s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (e.1 + s.1, e.2.1 + s.2.1, e.2.2 + s.2.2)

/-- Contributions of a list of rows. -/
def rowsContribs (w₁ w₂ : ℕ) (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ) (tgt : Tgt)
    (rows : List Row) : C3 :=
  let key (e : ℕ × ℕ × ℕ) (p : ℕ) (κ : Kind) : RKey :=
    (((wd w₁).1, (wd w₁).2, (wd w₂).1), p, e, κ)
  let one (e : ℕ × ℕ × ℕ) (p : ℕ) (co : ℚ) : List (ℚ × RKey) :=
    (expand tag w₁ w₂).map fun x => (co * x.1, key e p x.2)
  rows.foldr (fun row acc =>
    let e := addE row.1 shift
    let p := row.2.1 + padd
    let co := row.2.2 * fac
    match tgt with
    | .mass => (one e p co ++ acc.1, acc.2.1, acc.2.2)
    | .aux => (acc.1, acc.2.1, one e p co ++ acc.2.2)
    | .common => (acc.1, one e p co ++ acc.2.1, one (addE e (1, 0, 0)) p co ++ acc.2.2))
    ([], [], [])

def c3Add (x y : C3) : C3 := (x.1 ++ y.1, x.2.1 ++ y.2.1, x.2.2 ++ y.2.2)

/-- One `calc` call: rows of a family for the pair, or `none` if the record is missing. -/
def calcRows (recs : List ((Sec × Sec) × List Row)) (sym : Bool) (l r : Sec) (w₁ w₂ : ℕ)
    (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ) (tgt : Tgt) : Option C3 :=
  (rowsOf recs sym l r).map (rowsContribs w₁ w₂ fac tag shift padd tgt)

/-- All `calc` calls of one ordered section pair. -/
def pairContribs (l r : Sec) : Option C3 :=
  let w₁ := l.1
  let w₂ := r.1
  [calcRows rec_mass true l r w₁ w₂ 1 .scalar (0, 0, 0) 0 .mass,
   calcRows rec_mass true l r w₁ w₂ (1/2) .BA (0, 0, 0) 1 .common,
   calcRows rec_mass true l r w₁ w₂ 1 .scalar (0, 1, 0) 0 .common,
   calcRows rec_y true l r w₁ w₂ 1 .scalar (0, 0, 0) 0 .common,
   calcRows rec_tau true l r w₁ w₂ (1/2) .scalar (0, 0, 0) 0 .common,
   calcRows rec_nu false l r w₁ w₂ (-1/2) .A (0, 0, 0) 0 .common,
   calcRows rec_nu false r l w₁ w₂ (-1/2) .B (0, 0, 0) 0 .common,
   calcRows rec_t false l r w₁ w₂ (1/8) .B (0, 0, 0) 0 .aux,
   calcRows rec_beta false l r w₁ w₂ (-1/8) .scalar (0, 0, 0) 0 .aux,
   calcRows rec_v true l r w₁ w₂ (-1/8) .scalar (0, 0, 0) 0 .aux].foldr
    (fun x acc => x.bind fun x => acc.map (c3Add x)) (some ([], [], []))

/-- All ordered section pairs. -/
def contribs : Option C3 :=
  (sections.flatMap fun l => sections.map fun r => (l, r)).foldr
    (fun lr acc => (pairContribs lr.1 lr.2).bind fun x => acc.map (c3Add x)) (some ([], [], []))

end FCP.BFSSFixed52TrialAssembly
