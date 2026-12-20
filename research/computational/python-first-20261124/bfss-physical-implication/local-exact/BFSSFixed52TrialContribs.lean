import BFSSFixed52TrialAssembly
import BFSSFixed52RequestValues

/-! FIXED52 trial contributions and assembled integrals (owner option B).

`cMass`, `cH`, `cAux` are the contribution lists of the audit assembly rule (`contribs`), and
`massLoc`, `HLoc`, `auxLoc` the corresponding assembled sums of double Gaussian–orientation
integrals `Σ c · Jint k`. `contribs_some` (kernel) shows that no record is missing.
`assembled_split` cuts a sum into slices, so totals can be certified slice by slice. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52TrialContribs

open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly

theorem contribs_some : contribs.isSome = true := by decide +kernel

def cMass : List (ℚ × RKey) := (contribs.getD ([], [], [])).1
def cH : List (ℚ × RKey) := (contribs.getD ([], [], [])).2.1
def cAux : List (ℚ × RKey) := (contribs.getD ([], [], [])).2.2

noncomputable section

def massLoc : ℝ := assembled cMass
def HLoc : ℝ := assembled cH
def auxLoc : ℝ := assembled cAux

theorem assembled_append (L L' : List (ℚ × RKey)) :
    assembled (L ++ L') = assembled L + assembled L' := by
  induction L with
  | nil => simp [assembled]
  | cons x L ih => obtain ⟨c, k⟩ := x; simp only [List.cons_append, assembled, ih]; ring

theorem assembled_split (L : List (ℚ × RKey)) (n : ℕ) :
    assembled L = assembled (L.take n) + assembled (L.drop n) := by
  rw [← assembled_append, List.take_append_drop]

#print axioms contribs_some
#print axioms assembled_split

end

end FCP.BFSSFixed52TrialContribs
