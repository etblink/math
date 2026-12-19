import BFSSFixed52RequestCert

/-! FIXED52 section-pair assembly, generic layer (owner option B).

A contribution `(c, k)` is a rational coefficient `c` and a request key
`k = ((a, b, c'), p, (i, l, n), κ)`. Its meaning is `c · Jint k`, where `Jint k` is the
double Gaussian–orientation integral of `request_integral`. `assembled L = Σ c · Jint k`.

`ratSum reqs L` (computable) looks each key up in a list of requests and sums `c · v`; it
fails if a key is missing or has another transverse width than `b₀`. `assembled_eq`: if every
request in `reqs` is certified (`reqOK`), then `ratSum reqs L = some q` implies
`assembled L = gaussianCommonScale b₀ · q`. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52Assembly

open MeasureTheory
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52OrientationBridge
open FCP.BFSSFixed52RequestIntegral FCP.BFSSFixed52RequestCert

/-- A request key: widths, Gram power, invariant exponents, kind. -/
abbrev RKey := (ℚ × ℚ × ℚ) × ℕ × (ℕ × ℕ × ℕ) × Kind

def keyOf (r : Req) : RKey := (r.1, r.2.1, r.2.2.1, r.2.2.2.1)

/-- The value of a key in a request list. -/
def findVal (reqs : List Req) (k : RKey) : Option ℚ :=
  (reqs.find? fun r => decide (keyOf r = k)).map fun r => r.2.2.2.2

/-- `Σ c · v` over contributions, requiring every key found with transverse width `b₀`. -/
def ratSum (reqs : List Req) (b₀ : ℚ) : List (ℚ × RKey) → Option ℚ
  | [] => some 0
  | (c, k) :: L =>
    if k.1.2.1 = b₀ then
      (findVal reqs k).bind fun v => (ratSum reqs b₀ L).map fun s => c * v + s
    else none

noncomputable section

/-- The double integral of a request key. -/
def Jint (k : RKey) : ℝ :=
  ∫ z, conM k.2.2.2 z (gaussMat k.1.1 k.1.2.1 k.1.2.2 k.2.1 k.2.2.1 z) ∂law.prod law

/-- `Σ c · Jint k`. -/
def assembled : List (ℚ × RKey) → ℝ
  | [] => 0
  | (c, k) :: L => (c : ℝ) * Jint k + assembled L

theorem findVal_sound {reqs : List Req} (hall : reqs.all reqOK = true) {k : RKey} {v : ℚ}
    (h : findVal reqs k = some v) : Jint k = gaussianCommonScale (k.1.2.1 : ℝ) * (v : ℝ) := by
  unfold findVal at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hr
  have hkey : keyOf r = k := by simpa using List.find?_some hr
  subst hkey
  exact reqOK_sound r (List.all_eq_true.mp hall r hmem)

/-- Assembly soundness. -/
theorem assembled_eq {reqs : List Req} (hall : reqs.all reqOK = true) (b₀ : ℚ) :
    ∀ (L : List (ℚ × RKey)) (q : ℚ), ratSum reqs b₀ L = some q →
      assembled L = gaussianCommonScale (b₀ : ℝ) * (q : ℝ) := by
  intro L
  induction L with
  | nil =>
    intro q h
    simp only [ratSum, Option.some.injEq] at h
    subst h
    simp [assembled]
  | cons ck L ih =>
    obtain ⟨c, k⟩ := ck
    intro q h
    simp only [ratSum] at h
    split_ifs at h with hb
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    rw [assembled, findVal_sound hall hv, ih s hs, hb]
    push_cast
    ring

#print axioms assembled_eq

end

end FCP.BFSSFixed52Assembly
