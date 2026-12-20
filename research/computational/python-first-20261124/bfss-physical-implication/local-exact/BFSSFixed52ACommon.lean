import BFSSFixed52HBridge
import BFSSFixed52ASplit

/-! FIXED52 A bridge, part 1 (owner option B): the `s`-weighted common part.

For differentiable row polynomials and any real-linear `Y`, under O5 mass, y, τ and ν,

  `∫ s · (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + ⟪ψ, Y ψ⟫_ℝ) = N · commonS`,

with `s = eval sP = ‖x‖²` and `commonS` the `s`-shifted H contributions of the aux list
(`commonS_bridge`). The proof multiplies the per-pair H pieces by `s`: every aux key of a common
calc is its H key with the `s` exponent raised by one, so `SI (aux) = s · SI (H)` (`SI_aux`).
Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 2000

namespace FCP.BFSSFixed52ACommon

noncomputable section

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52GramInvariants FCP.BFSSFixed52Assembly
open FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs FCP.BFSSFixed52OrientationBridge
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KindFamily FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52ASplit

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

theorem rowsContribs_aux_common (w₁ w₂ : ℕ) (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ)
    (rows : List Row) :
    (rowsContribs w₁ w₂ fac tag shift padd .common rows).2.2 =
      rows.flatMap (rowH w₁ w₂ fac tag (addE shift (1, 0, 0)) padd) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [rowsContribs, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [← ih]
    congr 1

theorem rowsContribs_aux_aux (w₁ w₂ : ℕ) (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ)
    (rows : List Row) :
    (rowsContribs w₁ w₂ fac tag shift padd .aux rows).2.2 =
      rows.flatMap (rowH w₁ w₂ fac tag shift padd) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [rowsContribs, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [← ih]
    rfl

theorem ePoly_shift (e : ℕ × ℕ × ℕ) (x : Boson) :
    ePoly (addE e (1, 0, 0)) x = eval x.ofLp sP * ePoly e x := by
  simp only [ePoly, addE, add_zero, pow_succ, eval_mul, eval_pow]
  ring

/-- Aux keys of a common calc are its H keys shifted by `s`. -/
theorem SI_aux (w₁ w₂ : ℕ) (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ)
    (rows : List Row) (x : Boson) :
    SI (rowsContribs w₁ w₂ fac tag shift padd .common rows).2.2 x =
      eval x.ofLp sP * SI (rowsContribs w₁ w₂ fac tag shift padd .common rows).2.1 x := by
  rw [rowsContribs_aux_common, rowsContribs_H, SI, SI, sum_flatMap, sum_flatMap, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun row _ => ?_)
  rw [rowH, rowH, List.map_map, List.map_map, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [Function.comp_apply, Ik_factor, rkey]
  have : addE (addE row.1 shift) (1, 0, 0) = addE row.1 (addE shift (1, 0, 0)) := by
    simp only [addE, add_assoc]
  rw [← this, ePoly_shift]
  ring

/-- Integration of any list whose keys integrate. -/
theorem SI_list (L : List (ℚ × RKey))
    (hL : ∀ ck ∈ L, Integrable (Ik ck.2) ∧ (∫ x, Ik ck.2 x) = Jint ck.2) :
    Integrable (SI L) ∧ (∫ x, SI L x) = assembled L := by
  have hmem : ∀ ck ∈ L, Integrable (fun x => (ck.1 : ℝ) * Ik ck.2 x) ∧
      (∫ x, (ck.1 : ℝ) * Ik ck.2 x) = (ck.1 : ℝ) * Jint ck.2 := fun ck hck =>
    ⟨(hL ck hck).1.const_mul _, by rw [integral_const_mul, (hL ck hck).2]⟩
  obtain ⟨hI, hE⟩ := integral_list_sum L (fun ck x => (ck.1 : ℝ) * Ik ck.2 x)
    fun ck hck => (hmem ck hck).1
  refine ⟨hI, hE.trans ?_⟩
  rw [assembled_map]
  exact congrArg List.sum (List.map_congr_left fun ck hck => (hmem ck hck).2)

/-- Every key of a row-level list integrates. -/
theorem rowH_mem {l r : Sec} (hlr : (l, r) ∈ pairs) {fac : ℚ} {tag : Tag} {shift : ℕ × ℕ × ℕ}
    {padd : ℕ} {rows : List Row} {ck : ℚ × RKey}
    (h : ck ∈ rows.flatMap (rowH l.1 r.1 fac tag shift padd)) :
    Integrable (Ik ck.2) ∧ (∫ x, Ik ck.2 x) = Jint ck.2 := by
  obtain ⟨row, -, hrow⟩ := List.mem_flatMap.mp h
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hrow
  exact key_integral hlr _ _ _

/-- Scalar Gram-power-0 lists: `SI L = prof_l prof_r · Σ c · keyPoly`. -/
theorem SI_scalar {fam : Sec → Sec → List (ℚ × RKey)} (hkeys : keysOKf fam = true)
    {l r : Sec} (hlr : (l, r) ∈ pairs) (x : Boson) :
    SI (fam l r) x = prof l x * prof r x * famPoly fam l r x := by
  rw [SI, famPoly, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ck hck => ?_)
  have hk := List.all_eq_true.mp (List.all_eq_true.mp hkeys (l, r) hlr) ck hck
  simp only [decide_eq_true_eq] at hk
  obtain ⟨hw, hp, hκ⟩ := hk
  obtain ⟨co, abc, p, e, κ⟩ := ck
  simp only at hw hp hκ ⊢
  subst hw hp hκ
  rw [Ik_factor]
  simp only [conMP_scalar_zero, one_mul]
  rw [← prof_pair hlr, eval_keyPoly]
  ring

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)

/-- The `s`-weighted common part of the weighted identity. -/
theorem commonS_bridge (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ))
    (Y : Boson → Fermion2 →ₗ[ℝ] Fermion2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, rowPair s u core l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY s u core Y l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR s u core l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat s u core l r x j k + nuMat s u core l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    Integrable (fun x => eval x.ofLp sP * ((1 / 2 : ℝ) * ∑ d : Index,
        ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2 +
      eval x.ofLp uP * ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 +
      inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Y x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)))) ∧
    (∫ x, eval x.ofLp sP * ((1 / 2 : ℝ) * ∑ d : Index,
        ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2 +
      eval x.ofLp uP * ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 +
      inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Y x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)))) =
      N * commonS := by
  have hpt (x : Boson) : eval x.ofLp sP * ((1 / 2 : ℝ) * ∑ d : Index,
        ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2 +
      eval x.ofLp uP * ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 +
      inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Y x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x))) =
      (pairs.map fun lr => N * SI (commonSPair lr.1 lr.2) x).sum := by
    rw [kinetic_expand s u core hdiff, norm_sq_expand, pair_expand s u core Y, ← sum_mul_left,
      ← sum_add_map, ← sum_add_map, ← sum_mul_left]
    refine congrArg List.sum (List.map_congr_left fun lr hlr => ?_)
    obtain ⟨l, r⟩ := lr
    obtain ⟨hl, hr⟩ := mem_pairs hlr
    have hA := nuA_piece s u core hlr N x (hnu l hl r hr x)
    have hB := nuB_piece s u core hlr N x (hnu r hr l hl x)
    have hBA := BA_piece s u core hlr N x (hmass l hl r hr x)
    have hT := tau_piece s u core hlr N x (htau l hl r hr x)
    have hU : prof l x * prof r x * (eval x.ofLp uP * rowPair s u core l r x) =
        N * SI (uPair l r) x := by
      rw [SI_scalar keysOK_u hlr, uPoly_eq hlr, hmass l hl r hr x]
      ring
    have hY : prof l x * prof r x * rowPairY s u core Y l r x = N * SI (yPair l r) x := by
      rw [SI_scalar keysOK_y hlr, hy l hl r hr x]
      ring
    simp only [commonSPair, auxOf, SI, List.map_append, List.sum_append]
    have e1 := SI_aux l.1 r.1 (1/2) .BA (0, 0, 0) 1 (massRows l r) x
    have e2 := SI_aux l.1 r.1 1 .scalar (0, 1, 0) 0 (massRows l r) x
    have e3 := SI_aux l.1 r.1 1 .scalar (0, 0, 0) 0
      ((rowsOf FCP.BFSSFixed52TrialRows.rec_y true l r).getD []) x
    have e4 := SI_aux l.1 r.1 (1/2) .scalar (0, 0, 0) 0 (tauRows l r) x
    have e5 := SI_aux l.1 r.1 (-1/2) .A (0, 0, 0) 0 (nuRows l r) x
    have e6 := SI_aux l.1 r.1 (-1/2) .B (0, 0, 0) 0 (nuRows r l) x
    simp only [SI, massRows, tauRows, nuRows] at e1 e2 e3 e4 e5 e6
    simp only [SI, massBAPair, uPair, yPair, tauPair, nuAPair, nuBPair] at hA hB hBA hT hU hY
    simp only [kinPair]
    rw [e1, e2, e3, e4, e5, e6]
    linear_combination (eval x.ofLp sP) * (hBA + hA + hB + hT + hU + hY)
  have hint : ∀ lr ∈ pairs, Integrable (fun x => N * SI (commonSPair lr.1 lr.2) x) ∧
      (∫ x, N * SI (commonSPair lr.1 lr.2) x) = N * assembled (commonSPair lr.1 lr.2) := by
    intro lr hlr
    obtain ⟨l, r⟩ := lr
    obtain ⟨hI, hE⟩ := SI_list (commonSPair l r) fun ck hck => by
      simp only [commonSPair, auxOf, rowsContribs_aux_common, List.mem_append] at hck
      rcases hck with (((((h | h) | h) | h) | h) | h) <;> exact rowH_mem hlr h
    exact ⟨hI.const_mul N, by rw [integral_const_mul, hE]⟩
  simp_rw [hpt]
  have hout := integral_list_sum pairs (fun lr x => N * SI (commonSPair lr.1 lr.2) x)
    fun lr hlr => (hint lr hlr).1
  refine ⟨hout.1, hout.2.trans ?_⟩
  rw [List.map_congr_left fun lr hlr => (hint lr hlr).2, sum_mul_left, commonS, assembled_flatMap]

end
#print axioms SI_aux
#print axioms commonS_bridge

end FCP.BFSSFixed52ACommon
