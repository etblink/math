import BFSSFixed52TrialContribs

/-! FIXED52 hinted assembly sums (owner option B).

`ratSumH reqs b₀ L I` evaluates `Σ c · v` over contributions `L`, reading each value at the
hinted index of `I` in `reqs` and checking that the request there has the contribution's key.
A wrong hint makes the result `none`; hints never affect soundness, only the kernel's cost
(one key comparison per contribution instead of a search).

* `assembled_eqH`: if all requests are certified, `ratSumH reqs b₀ L I = some q` gives
  `assembled L = gaussianCommonScale b₀ · q`;
* `assembled_chunks`: `assembled L = Σ_{j<m} assembled ((L.drop (j N)).take N)` when
  `L.length ≤ m N`. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52AssemblyHint

open FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52RequestCert FCP.BFSSFixed52Assembly
open FCP.BFSSFixed52TrialContribs

def ratSumH (reqs : List Req) (b₀ : ℚ) : List (ℚ × RKey) → List ℕ → Option ℚ
  | [], [] => some 0
  | (c, k) :: L, i :: I =>
    if k.1.2.1 = b₀ then
      (reqs[i]?).bind fun r =>
        if keyOf r = k then (ratSumH reqs b₀ L I).map fun s => c * r.2.2.2.2 + s else none
    else none
  | _, _ => none

noncomputable section

theorem assembled_eqH {reqs : List Req} (hall : reqs.all reqOK = true) (b₀ : ℚ) :
    ∀ (L : List (ℚ × RKey)) (I : List ℕ) (q : ℚ), ratSumH reqs b₀ L I = some q →
      assembled L = gaussianCommonScale (b₀ : ℝ) * (q : ℝ) := by
  intro L
  induction L with
  | nil =>
    intro I q h
    cases I with
    | nil =>
      simp only [ratSumH, Option.some.injEq] at h
      subst h
      simp [assembled]
    | cons i I => simp [ratSumH] at h
  | cons ck L ih =>
    obtain ⟨c, k⟩ := ck
    intro I q h
    cases I with
    | nil => simp [ratSumH] at h
    | cons i I =>
      simp only [ratSumH] at h
      split_ifs at h with hb
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨r, hr, h⟩ := h
      split_ifs at h with hk
      rw [Option.map_eq_some_iff] at h
      obtain ⟨s, hs, rfl⟩ := h
      have hmem : r ∈ reqs := List.mem_of_getElem? hr
      have hJ : Jint k = gaussianCommonScale (b₀ : ℝ) * (r.2.2.2.2 : ℝ) := by
        rw [← hk, ← hb, ← hk]
        exact reqOK_sound r (List.all_eq_true.mp hall r hmem)
      rw [assembled, hJ, ih I s hs]
      push_cast
      ring

theorem assembled_chunks (N : ℕ) :
    ∀ (m : ℕ) (L : List (ℚ × RKey)), L.length ≤ m * N →
      assembled L = ((List.range m).map fun j => assembled ((L.drop (j * N)).take N)).sum := by
  intro m
  induction m with
  | zero =>
    intro L hL
    have : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hL)
    subst this
    simp [assembled]
  | succ m ih =>
    intro L hL
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
      assembled_split L N]
    simp only [zero_mul, List.drop_zero]
    congr 1
    rw [ih (L.drop N) (by simp; rw [Nat.succ_mul] at hL; omega)]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, List.drop_drop, Nat.succ_mul]
    congr 2
    ring_nf

#print axioms assembled_eqH
#print axioms assembled_chunks

end

end FCP.BFSSFixed52AssemblyHint
