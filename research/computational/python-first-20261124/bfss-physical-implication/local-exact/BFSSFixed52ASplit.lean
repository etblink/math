import BFSSFixed52HSplit

/-! FIXED52 A split (owner option B): the assembled aux integral `auxLoc` (the `s`-weighted
identity, `W = s = ‖x‖²`) is the sum of

* the `s`-shifted common contributions (every H contribution with the `s` exponent raised by one;
  `commonS`), and
* the three weight corrections `t` (factor `1/8`, kind `B`), `β` (factor `−1/8`) and `v`
  (factor `−1/8`) (`corrLoc`).

`cAux_eq` is decided by the kernel from `pairContribs`. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 2000

namespace FCP.BFSSFixed52ASplit

open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit

/-- The aux part of a common calc (the `s`-shifted H contributions). -/
def auxOf (recs : List ((Sec × Sec) × List FCP.BFSSFixed52TrialRows.Row)) (sym : Bool) (l r : Sec)
    (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 fac tag shift padd .common ((rowsOf recs sym l r).getD [])).2.2

def tPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 (1/8) .B (0, 0, 0) 0 .aux
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_t false l r).getD [])).2.2

def betaPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 (-1/8) .scalar (0, 0, 0) 0 .aux
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_beta false l r).getD [])).2.2

def vPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 (-1/8) .scalar (0, 0, 0) 0 .aux
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_v true l r).getD [])).2.2

/-- The `s`-shifted common contributions of an ordered pair, in assembly order. -/
def commonSPair (l r : Sec) : List (ℚ × RKey) :=
  auxOf FCP.BFSSFixed52TrialRows.rec_mass true l r (1/2) .BA (0, 0, 0) 1 ++
  auxOf FCP.BFSSFixed52TrialRows.rec_mass true l r 1 .scalar (0, 1, 0) 0 ++
  auxOf FCP.BFSSFixed52TrialRows.rec_y true l r 1 .scalar (0, 0, 0) 0 ++
  auxOf FCP.BFSSFixed52TrialRows.rec_tau true l r (1/2) .scalar (0, 0, 0) 0 ++
  auxOf FCP.BFSSFixed52TrialRows.rec_nu false l r (-1/2) .A (0, 0, 0) 0 ++
  (rowsContribs l.1 r.1 (-1/2) .B (0, 0, 0) 0 .common
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_nu false r l).getD [])).2.2

def aPair (l r : Sec) : List (ℚ × RKey) := commonSPair l r ++ tPair l r ++ betaPair l r ++ vPair l r

set_option maxRecDepth 100000 in
/-- The audit's aux list is the concatenation of the per-pair aux contributions. -/
theorem cAux_eq : cAux = pairs.flatMap fun lr => aPair lr.1 lr.2 := by decide +kernel

noncomputable section

def commonS : ℝ := assembled (pairs.flatMap fun lr => commonSPair lr.1 lr.2)

def corrLoc : ℝ :=
  assembled (pairs.flatMap fun lr => tPair lr.1 lr.2) +
    assembled (pairs.flatMap fun lr => betaPair lr.1 lr.2) +
    assembled (pairs.flatMap fun lr => vPair lr.1 lr.2)

/-- **A split.** `auxLoc = commonS + corrLoc`. -/
theorem auxLoc_split : auxLoc = commonS + corrLoc := by
  rw [auxLoc, cAux_eq, assembled_flatMap, commonS, corrLoc]
  simp only [assembled_flatMap, aPair, assembled_append, sum_add_map]
  ring

end

#print axioms cAux_eq
#print axioms auxLoc_split

end FCP.BFSSFixed52ASplit
