import BFSSFixed52GradientKernels

/-! FIXED52 kinetic bridge, part 4 (owner option B): row-level integration of contributions of
every kind and Gram power.

* `Ik k x = ∫ conMP κ z p x · keyPoly(e)(x) · kernel_{(a,b,c)}(z, x) d(law × law)` is the
  pointwise integrand of the request key `k = ((a, b, c), p, e, κ)`;
* `rowsContribs_H`: the H list of `rowsContribs … .common rows` is the explicit `flatMap` over
  rows and kind expansions;
* `rows_integral`: for an ordered section pair, any rows, tag, factor and Gram increment,
  `x ↦ Σ_{(c,k) ∈ H list} c · Ik k x` is integrable with integral `assembled (H list)`.

Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52KindFamily

noncomputable section

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52RequestIntegral
open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KindIntegral

abbrev Row := FCP.BFSSFixed52TrialRows.Row

/-- The pointwise integrand of a request key. -/
def Ik (k : RKey) (x : Boson) : ℝ :=
  ∫ z, conMP k.2.2.2 z k.2.1 x * eval x.ofLp (keyPoly k) *
    kernel k.1.1 k.1.2.1 k.1.2.2 z x ∂law.prod law

/-- The key of a row contribution (as in `rowsContribs`). -/
def rkey (w₁ w₂ : ℕ) (e : ℕ × ℕ × ℕ) (p : ℕ) (κ : Kind) : RKey :=
  (((wd w₁).1, (wd w₁).2, (wd w₂).1), p, e, κ)

/-- The H list of one row. -/
def rowH (w₁ w₂ : ℕ) (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ) (row : Row) :
    List (ℚ × RKey) :=
  (expand tag w₁ w₂).map fun x =>
    (row.2.2 * fac * x.1, rkey w₁ w₂ (addE row.1 shift) (row.2.1 + padd) x.2)

theorem rowsContribs_H (w₁ w₂ : ℕ) (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ)
    (rows : List Row) :
    (rowsContribs w₁ w₂ fac tag shift padd .common rows).2.1 =
      rows.flatMap (rowH w₁ w₂ fac tag shift padd) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [rowsContribs, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [← ih]
    rfl

theorem key_integral {l r : Sec} (hlr : (l, r) ∈ pairs) (p : ℕ) (e : ℕ × ℕ × ℕ) (κ : Kind) :
    Integrable (Ik (rkey l.1 r.1 e p κ)) ∧ (∫ x, Ik (rkey l.1 r.1 e p κ) x) = Jint (rkey l.1 r.1 e p κ) := by
  obtain ⟨hl, hr⟩ := mem_pairs hlr
  have sl := List.all_eq_true.mp secOK_true l hl
  have sr := List.all_eq_true.mp secOK_true r hr
  simp only [decide_eq_true_eq] at sl sr
  obtain ⟨hb, hba, hlb⟩ := sl
  obtain ⟨-, hrb', hrb⟩ := sr
  have hbc : (wd l.1).2 ≤ (wd r.1).1 := by rw [hlb, ← hrb]; exact hrb'
  exact kind_Jint hb hba hbc κ p e

theorem rows_integral {l r : Sec} (hlr : (l, r) ∈ pairs) (fac : ℚ) (tag : Tag) (padd : ℕ)
    (rows : List Row) :
    Integrable (fun x => (((rowsContribs l.1 r.1 fac tag (0, 0, 0) padd .common rows).2.1).map
        fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum) ∧
      (∫ x, (((rowsContribs l.1 r.1 fac tag (0, 0, 0) padd .common rows).2.1).map
        fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum) =
        assembled (rowsContribs l.1 r.1 fac tag (0, 0, 0) padd .common rows).2.1 := by
  rw [rowsContribs_H]
  have hmem : ∀ ck ∈ rows.flatMap (rowH l.1 r.1 fac tag (0, 0, 0) padd),
      Integrable (fun x => (ck.1 : ℝ) * Ik ck.2 x) ∧
        (∫ x, (ck.1 : ℝ) * Ik ck.2 x) = (ck.1 : ℝ) * Jint ck.2 := by
    intro ck hck
    obtain ⟨row, -, hrow⟩ := List.mem_flatMap.mp hck
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨hi, he⟩ := key_integral hlr (row.2.1 + padd) (addE row.1 (0, 0, 0)) y.2
    exact ⟨hi.const_mul _, by rw [integral_const_mul, he]⟩
  obtain ⟨hI, hE⟩ := integral_list_sum _ (fun ck x => (ck.1 : ℝ) * Ik ck.2 x)
    fun ck hck => (hmem ck hck).1
  refine ⟨hI, ?_⟩
  rw [hE, assembled_map]
  exact congrArg List.sum (List.map_congr_left fun ck hck => (hmem ck hck).2)

end

#print axioms rowsContribs_H
#print axioms rows_integral

end FCP.BFSSFixed52KindFamily
