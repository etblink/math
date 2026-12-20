import BFSSFixed52PotentialBridge

/-! FIXED52 H split (owner option B): the assembled H integral `HLoc` is the sum of its potential
part `potLoc` (the `u`-shifted mass and `y` contributions, see `BFSSFixed52PotentialBridge`) and
its kinetic part `kinLoc` (the mass `½ BA` contributions with Gram power `+1`, the `½ τ`
contributions and the two `−½ ν` contributions).

`cH_eq` is decided by the kernel from the audit assembly rule `pairContribs`; the rest is list
algebra. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 2000

namespace FCP.BFSSFixed52HSplit

open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge

/-- Mass rows, factor `½`, kind `BA`, Gram power `+1` (H list). -/
def massBAPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 (1/2) .BA (0, 0, 0) 1 .common
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_mass true l r).getD [])).2.1

/-- `τ` rows, factor `½`, scalar (H list). -/
def tauPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 (1/2) .scalar (0, 0, 0) 0 .common
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_tau true l r).getD [])).2.1

/-- `ν` rows of `(l, r)`, factor `−½`, kind `A` (H list). -/
def nuAPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 (-1/2) .A (0, 0, 0) 0 .common
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_nu false l r).getD [])).2.1

/-- `ν` rows of the swapped pair `(r, l)`, factor `−½`, kind `B` (H list). -/
def nuBPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 (-1/2) .B (0, 0, 0) 0 .common
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_nu false r l).getD [])).2.1

/-- All H contributions of an ordered section pair, in assembly order. -/
def hPair (l r : Sec) : List (ℚ × RKey) :=
  massBAPair l r ++ uPair l r ++ yPair l r ++ tauPair l r ++ nuAPair l r ++ nuBPair l r

set_option maxRecDepth 100000 in
/-- The audit's H list is the concatenation of the per-pair H contributions. -/
theorem cH_eq : cH = pairs.flatMap fun lr => hPair lr.1 lr.2 := by decide +kernel

noncomputable section

/-- The assembled kinetic contributions. -/
def kinLoc : ℝ :=
  assembled (pairs.flatMap fun lr => massBAPair lr.1 lr.2) +
    assembled (pairs.flatMap fun lr => tauPair lr.1 lr.2) +
    assembled (pairs.flatMap fun lr => nuAPair lr.1 lr.2) +
    assembled (pairs.flatMap fun lr => nuBPair lr.1 lr.2)

theorem assembled_flatMap {ι : Type*} (L : List ι) (f : ι → List (ℚ × RKey)) :
    assembled (L.flatMap f) = (L.map fun i => assembled (f i)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.flatMap_cons, assembled_append, ih, List.map_cons, List.sum_cons]

theorem sum_add_map {ι : Type*} (L : List ι) (f g : ι → ℝ) :
    (L.map fun i => f i + g i).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **H split.** `HLoc = potLoc + kinLoc`. -/
theorem HLoc_split : HLoc = potLoc + kinLoc := by
  rw [HLoc, cH_eq, assembled_flatMap, potLoc, kinLoc]
  simp only [assembled_flatMap, hPair, assembled_append, sum_add_map]
  ring

end

#print axioms cH_eq
#print axioms HLoc_split

end FCP.BFSSFixed52HSplit
