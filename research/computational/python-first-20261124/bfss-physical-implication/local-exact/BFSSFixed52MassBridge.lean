import BFSSFixed52NativeProfileBinding
import BFSSFixed52TrialContribs

/-! FIXED52 mass bridge (owner option B): the trial expansion (O2) and the native Gaussian
mass integral, with the mass-family polynomial identities (O5) as an explicit hypothesis.

Let `ψ = trial s u core gaussianProfile` be the native 52-row trial, for **arbitrary** real
functions `s u` and cores `core : Family → ℕ → Boson 2 → Fermion 2`. Group the native rows by
section `secOf ρ = (width index, degree)` and set, for an ordered section pair `(l, r)`,

* `rowPair l r X = Σ_{ρ ∈ l} Σ_{ρ' ∈ r} c_ρ c_ρ' ⟪rowPolynomial ρ X, rowPolynomial ρ' X⟫_ℝ`
  (real inner product, i.e. `Re ⟪·,·⟫_ℂ`);
* `massPoly l r X = Σ_{(co, k) ∈ massPair l r} co · (sⁱ uˡ vⁿ)(X)`, the frozen mass record of
  the pair (with `s, u, v` the trace, `e₂` and determinant of the local Gram polynomial).

`mass_bridge`: if `rowPair l r = N · massPoly l r` pointwise for all 16 × 16 ordered section
pairs (hypothesis **O5 mass**, one common real `N`), then

  `∫ ‖ψ X‖² dX = N · massLoc`,

with `massLoc` the audit-assembled mass (`BFSSFixed52TrialContribs`, CI-qualified in the BV gate).
Proved here: the expansion of `‖Σ a_ρ • v_ρ‖²`, the regrouping by sections (row coverage,
duplicate-free sections and width agreement decided by the kernel), `profile_product`, Fubini
through the integrability of the local chain, and the kernel-decided identification of `cMass`
with the per-pair mass lists. Nothing is assumed about the cores; O5 is the only premise. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52MassBridge

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52RequestIntegral
open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly
open FCP.BFSSFixed52TrialContribs FCP.BFSSFixed52GramInvariants FCP.BFSSFixed52NativeProfileBinding

abbrev Sec := FCP.BFSSFixed52TrialRows.Sec
abbrev sections := FCP.BFSSFixed52TrialRows.sections
abbrev NRow := FCP.BFSSFixed52.Row

/-! ### Computable part -/

def secOf (ρ : NRow) : Sec := (ρ.width.val, ρ.degree)

def rowsAt (l : Sec) : List NRow :=
  FCP.BFSSFixed52.rows.filter fun ρ => decide (secOf ρ = l)

/-- Ordered section pairs, in assembly order. -/
def pairs : List (Sec × Sec) := sections.flatMap fun l => sections.map fun r => (l, r)

/-- The frozen mass contributions of one ordered section pair. -/
def massPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 1 .scalar (0, 0, 0) 0 .mass
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_mass true l r).getD [])).1

theorem mem_pairs {lr : Sec × Sec} (h : lr ∈ pairs) : lr.1 ∈ sections ∧ lr.2 ∈ sections := by
  obtain ⟨l, r⟩ := lr
  simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨l', hl', r', hr', h1, h2⟩ := h
  subst h1 h2
  exact ⟨hl', hr'⟩

theorem sections_nodup : sections.Nodup := by decide +kernel

theorem rows_cover : FCP.BFSSFixed52.rows.all (fun ρ => decide (secOf ρ ∈ sections)) = true := by
  decide +kernel

theorem widths_agree : (List.finRange 2).all
    (fun i => decide (FCP.BFSSFixed52.widths i = wd i.val)) = true := by decide +kernel

/-- Every section has widths `0 < b ≤ a` with the common transverse width of section `(0,1)`. -/
def secOK : Bool := sections.all fun l =>
  decide (0 < (wd l.1).2 ∧ (wd l.1).2 ≤ (wd l.1).1 ∧ (wd l.1).2 = (wd 0).2)

theorem secOK_true : secOK = true := by decide +kernel

/-- Every mass key of a pair carries the pair's widths, Gram power `0` and the scalar kind. -/
def keysOK : Bool := pairs.all fun lr => (massPair lr.1 lr.2).all fun ck =>
  decide (ck.2.1 = ((wd lr.1.1).1, (wd lr.1.1).2, (wd lr.2.1).1) ∧ ck.2.2.1 = 0 ∧
    ck.2.2.2.2 = Kind.scalar)

theorem keysOK_true : keysOK = true := by decide +kernel

set_option synthInstance.maxSize 2000 in
theorem cMass_eq : cMass = pairs.flatMap fun lr => massPair lr.1 lr.2 := by decide +kernel

/-! ### List algebra -/

section ListAlgebra

variable {ι κ M : Type*} [AddCommMonoid M]

theorem sum_ite_nodup {S : List Sec} (hS : S.Nodup) {s : Sec} (hs : s ∈ S) (c : M) :
    (S.map fun t => if s = t then c else 0).sum = c := by
  induction S with
  | nil => simp at hs
  | cons t S ih =>
    obtain ⟨hnot, hS'⟩ := List.nodup_cons.mp hS
    simp only [List.map_cons, List.sum_cons]
    by_cases h : s = t
    · subst h
      have : (S.map fun t => if s = t then c else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hy
        have : s ≠ t' := fun h => hnot (h ▸ ht')
        simp [this]
      simp [this]
    · simp only [h, ↓reduceIte, zero_add]
      exact ih hS' (by simpa [h] using hs)

theorem group_sum (L : List ι) (k : ι → Sec) (f : ι → M) {S : List Sec} (hS : S.Nodup)
    (hk : ∀ x ∈ L, k x ∈ S) :
    (L.map f).sum = (S.map fun s => ((L.filter fun x => decide (k x = s)).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hrest := ih fun y hy => hk y (List.mem_cons_of_mem _ hy)
    have hsplit : (S.map fun s => (((x :: L).filter fun y => decide (k y = s)).map f).sum) =
        S.map fun s => (if k x = s then f x else 0) +
          ((L.filter fun y => decide (k y = s)).map f).sum := by
      refine List.map_congr_left fun s _ => ?_
      by_cases h : k x = s <;> simp [h]
    rw [hsplit, List.sum_map_add, sum_ite_nodup hS (hk x List.mem_cons_self), List.map_cons,
      List.sum_cons, hrest]

theorem sum_comm (A : List ι) (B : List κ) (f : ι → κ → M) :
    (A.map fun i => (B.map fun j => f i j).sum).sum =
      (B.map fun j => (A.map fun i => f i j).sum).sum := by
  induction A with
  | nil => simp
  | cons i A ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem sum_flatMap (A : List ι) (g : ι → List κ) (f : κ → M) :
    ((A.flatMap g).map f).sum = (A.map fun i => ((g i).map f).sum).sum := by
  induction A with
  | nil => simp
  | cons i A ih => simp [List.flatMap_cons, ih]

end ListAlgebra

theorem sum_mul_left {ι : Type*} (L : List ι) (a : ℝ) (f : ι → ℝ) :
    (L.map fun i => a * f i).sum = a * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem integral_list_sum {ι : Type*} (L : List ι) (f : ι → Boson → ℝ)
    (hf : ∀ i ∈ L, Integrable (f i)) :
    Integrable (fun x => (L.map fun i => f i x).sum) ∧
      (∫ x, (L.map fun i => f i x).sum) = (L.map fun i => ∫ x, f i x).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hI, hE⟩ := ih fun j hj => hf j (List.mem_cons_of_mem _ hj)
    have hi := hf i List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hi.add hI, by rw [integral_add hi hI, hE]⟩

/-! ### Real side -/

noncomputable section

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

/-- The audit polynomial `sⁱ uˡ vⁿ` of a key. -/
def keyPoly (k : RKey) : Poly := sP ^ k.2.2.1.1 * uP ^ k.2.2.1.2.1 * vP ^ k.2.2.1.2.2

/-- The frozen mass polynomial of an ordered section pair. -/
def massPoly (l r : Sec) (x : Boson) : ℝ :=
  ((massPair l r).map fun ck => (ck.1 : ℝ) * eval x.ofLp (keyPoly ck.2)).sum

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)

/-- The row-pair Gram sum of an ordered section pair (real inner product). -/
def rowPair (l r : Sec) (x : Boson) : ℝ :=
  ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' =>
    (ρ.coefficient : ℝ) * ρ'.coefficient *
      inner ℝ (FCP.BFSSFixed52.rowPolynomial s u core ρ x)
        (FCP.BFSSFixed52.rowPolynomial s u core ρ' x)).sum).sum

/-- The native section profile. -/
def prof (l : Sec) (x : Boson) : ℝ := FCP.BFSSFixed52.gaussianProfile (wd l.1) x

theorem inner_sum_left {ι : Type*} (L : List ι) (v : ι → Fermion2) (w : Fermion2) :
    inner ℝ (L.map v).sum w = (L.map fun i => inner ℝ (v i) w).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, inner_add_left, ih]

theorem inner_sum_right {ι : Type*} (L : List ι) (v : ι → Fermion2) (w : Fermion2) :
    inner ℝ w (L.map v).sum = (L.map fun i => inner ℝ w (v i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, inner_add_right, ih]

theorem width_of_mem {l : Sec} {ρ : NRow} (h : ρ ∈ rowsAt l) :
    FCP.BFSSFixed52.widths ρ.width = wd l.1 := by
  have hl : secOf ρ = l := by simpa using (List.mem_filter.mp h).2
  have hw := List.all_eq_true.mp widths_agree ρ.width (List.mem_finRange _)
  rw [← hl]
  simpa [secOf] using hw

/-- O2: the pointwise expansion of `‖ψ‖²` into section pairs. -/
theorem norm_sq_expand (x : Boson) :
    ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 =
      (pairs.map fun lr => prof lr.1 x * prof lr.2 x * rowPair s u core lr.1 lr.2 x).sum := by
  set R := FCP.BFSSFixed52.rows
  set V := fun ρ : NRow => FCP.BFSSFixed52.rowPolynomial s u core ρ x
  set A := fun ρ : NRow =>
    (ρ.coefficient : ℝ) * FCP.BFSSFixed52.gaussianProfile (FCP.BFSSFixed52.widths ρ.width) x
  have hψ : FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x =
      (R.map fun ρ => A ρ • V ρ).sum := rfl
  have hcov : ∀ ρ ∈ R, secOf ρ ∈ sections := fun ρ hρ => by
    simpa using List.all_eq_true.mp rows_cover ρ hρ
  have hA {l : Sec} {ρ : NRow} (h : ρ ∈ rowsAt l) : A ρ = ρ.coefficient * prof l x := by
    simp only [A, prof, width_of_mem h]
  rw [← real_inner_self_eq_norm_sq, hψ, inner_sum_left]
  simp_rw [inner_sum_right, real_inner_smul_left, real_inner_smul_right]
  rw [group_sum R secOf _ sections_nodup hcov]
  have step (l : Sec) :
      ((rowsAt l).map fun ρ => (R.map fun ρ' => A ρ * (A ρ' * inner ℝ (V ρ) (V ρ'))).sum).sum =
        (sections.map fun r => prof l x * prof r x * rowPair s u core l r x).sum := by
    have h1 : ∀ ρ ∈ rowsAt l, (R.map fun ρ' => A ρ * (A ρ' * inner ℝ (V ρ) (V ρ'))).sum =
        (sections.map fun r => ((rowsAt r).map fun ρ' =>
          prof l x * prof r x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
            inner ℝ (V ρ) (V ρ'))).sum).sum := by
      intro ρ hρ
      rw [group_sum R secOf _ sections_nodup hcov]
      refine congrArg List.sum (List.map_congr_left fun r _ =>
        congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_))
      rw [hA hρ, hA hρ']
      ring
    rw [List.map_congr_left h1, sum_comm]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [rowPair, V, ← sum_mul_left]
  refine (congrArg List.sum (List.map_congr_left fun l _ => step l)).trans ?_
  rw [pairs, sum_flatMap]
  simp only [List.map_map, Function.comp_def]

/-! ### The Gaussian integral of one mass term -/

theorem const_value (P : Poly) (z : Pair) (x : Boson) :
    value (MvPolynomial.map (algebraMap ℝ C(Pair, ℝ)) P) z x = eval x.ofLp P := by
  unfold value
  rw [eval₂_map]
  rfl

theorem term_integral {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (P : Poly) :
    Integrable (fun x : Boson =>
        FCP.BFSSFixed52.gaussianProfile (a, b) x * FCP.BFSSFixed52.gaussianProfile (c, b) x *
          eval x.ofLp P) ∧
      (∫ x : Boson, FCP.BFSSFixed52.gaussianProfile (a, b) x *
          FCP.BFSSFixed52.gaussianProfile (c, b) x * eval x.ofLp P) =
        ∫ z, (∫ x : Boson, eval x.ofLp P *
          Real.exp (-quad (pairMatrix a b c z) x.ofLp)) ∂law.prod law := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
  set W := MvPolynomial.map (algebraMap ℝ C(Pair, ℝ)) P
  have hI := weighted_integrable W hb' hba' hbc'
  have hval (z : Pair) (x : Boson) : value W z x = eval x.ofLp P := const_value P z x
  have hpt (x : Boson) : FCP.BFSSFixed52.gaussianProfile (a, b) x *
      FCP.BFSSFixed52.gaussianProfile (c, b) x * eval x.ofLp P =
        ∫ z, weighted W a b c z x ∂law.prod law := by
    rw [profile_product]
    simp only [weighted, hval]
    rw [integral_const_mul]
    ring
  simp_rw [hpt]
  refine ⟨hI.integral_prod_right, ?_⟩
  rw [weighted_swap W hb' hba' hbc']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [weighted, hval, kernel, profile_pair, pairMatrix]

theorem Jint_scalar (a b c : ℚ) (e : ℕ × ℕ × ℕ) :
    Jint ((a, b, c), 0, e, Kind.scalar) =
      ∫ z, (∫ x : Boson, eval x.ofLp (keyPoly ((a, b, c), 0, e, Kind.scalar)) *
        Real.exp (-quad (pairMatrix a b c z) x.ofLp)) ∂law.prod law := by
  simp [Jint, conM, gaussMat, keyPoly]

/-- One mass term: integrable, with integral `Jint`. -/
theorem mass_term {lr : Sec × Sec} (hlr : lr ∈ pairs) {ck : ℚ × RKey}
    (hck : ck ∈ massPair lr.1 lr.2) :
    Integrable (fun x => prof lr.1 x * prof lr.2 x * eval x.ofLp (keyPoly ck.2)) ∧
      (∫ x, prof lr.1 x * prof lr.2 x * eval x.ofLp (keyPoly ck.2)) = Jint ck.2 := by
  have hk := List.all_eq_true.mp (List.all_eq_true.mp keysOK_true lr hlr) ck hck
  simp only [decide_eq_true_eq] at hk
  obtain ⟨hw, hp, hκ⟩ := hk
  obtain ⟨l, r⟩ := lr
  obtain ⟨hl, hr⟩ := mem_pairs hlr
  have sl := List.all_eq_true.mp secOK_true l hl
  have sr := List.all_eq_true.mp secOK_true r hr
  simp only [decide_eq_true_eq] at sl sr
  obtain ⟨hb, hba, hlb⟩ := sl
  obtain ⟨-, hrb', hrb⟩ := sr
  obtain ⟨co, abc, p, e, κ⟩ := ck
  simp only at hw hp hκ ⊢
  subst hw hp hκ
  have hpl : prof l = FCP.BFSSFixed52.gaussianProfile ((wd l.1).1, (wd l.1).2) := rfl
  have hpr : prof r = FCP.BFSSFixed52.gaussianProfile ((wd r.1).1, (wd l.1).2) := by
    rw [hlb, ← hrb]
    rfl
  rw [hpl, hpr, Jint_scalar]
  exact term_integral hb hba (by rw [hlb, ← hrb]; exact hrb')
    (keyPoly (_, 0, e, Kind.scalar))

theorem assembled_map (L : List (ℚ × RKey)) :
    assembled L = (L.map fun ck => (ck.1 : ℝ) * Jint ck.2).sum := by
  induction L with
  | nil => rfl
  | cons ck L ih => simp only [assembled, List.map_cons, List.sum_cons, ih]

/-- The mass bridge: O5 (mass) ⇒ `∫ ‖ψ‖² = N · massLoc`. -/
theorem mass_bridge (N : ℝ)
    (hO5 : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, rowPair s u core l r x = N * massPoly l r x) :
    (∫ x, ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2) =
      N * massLoc := by
  have hmem {lr : Sec × Sec} (h : lr ∈ pairs) := mem_pairs h
  let T (lr : Sec × Sec) (ck : ℚ × RKey) (x : Boson) : ℝ :=
    N * ck.1 * (prof lr.1 x * prof lr.2 x * eval x.ofLp (keyPoly ck.2))
  have hpt (x : Boson) :
      ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 =
        (pairs.map fun lr => ((massPair lr.1 lr.2).map fun ck => T lr ck x).sum).sum := by
    rw [norm_sq_expand]
    refine congrArg List.sum (List.map_congr_left fun lr hlr => ?_)
    rw [hO5 _ (hmem hlr).1 _ (hmem hlr).2, massPoly, ← sum_mul_left, ← sum_mul_left]
    refine congrArg List.sum (List.map_congr_left fun ck _ => ?_)
    simp only [T]
    ring
  have hterm {lr : Sec × Sec} (hlr : lr ∈ pairs) {ck : ℚ × RKey}
      (hck : ck ∈ massPair lr.1 lr.2) :
      Integrable (T lr ck) ∧ (∫ x, T lr ck x) = N * (ck.1 * Jint ck.2) := by
    obtain ⟨hi, he⟩ := mass_term hlr hck
    refine ⟨hi.const_mul _, ?_⟩
    simp only [T]
    rw [integral_const_mul, he]
    ring
  have hinner {lr : Sec × Sec} (hlr : lr ∈ pairs) :=
    integral_list_sum (massPair lr.1 lr.2) (T lr) fun ck hck => (hterm hlr hck).1
  simp_rw [hpt]
  rw [(integral_list_sum pairs _ fun lr hlr => (hinner hlr).1).2]
  rw [massLoc, cMass_eq, assembled_map, sum_flatMap, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun lr hlr => ?_)
  rw [(hinner hlr).2, ← sum_mul_left]
  exact congrArg List.sum (List.map_congr_left fun ck hck => (hterm hlr hck).2)

/-! ### Native statement -/

/-- The audit's `s` is the native `invariantS`. -/
theorem native_s (x : Boson) :
    eval x.ofLp sP = FCP.BFSSFixed52.invariantS (FCP.BFSSFixed52.trialCoordinates x) := by
  simp only [sP, FCP.BFSSFixed52HaffIdentity.psum, pow_one, Matrix.trace, Matrix.diag,
    FCP.BFSSFixed52HaffIdentity.Gm, Matrix.of_apply, FCP.BFSSFixed52GramRecursion.gram, eval_sum,
    eval_mul, eval_X, FCP.BFSSFixed52.invariantS, FCP.BFSSFixed52.trialCoordinates, sq]
  exact Finset.sum_comm

/-- The audit's `u` is the native `invariantU`. -/
theorem native_u (x : Boson) :
    eval x.ofLp uP = FCP.BFSSFixed52.invariantU (FCP.BFSSFixed52.trialCoordinates x) := by
  have hU (y : FCP.BFSSFixed52.TrialCoordinates) : FCP.BFSSFixed52.invariantU y =
      ∑ a : Fin 3, ∑ b ∈ Finset.Ioi a, ((∑ i : Fin 9, y i a * y i a) * (∑ i : Fin 9, y i b * y i b) -
        (∑ i : Fin 9, y i a * y i b) ^ 2) := rfl
  have h0 (f : Fin 3 → ℝ) : ∑ b ∈ Finset.Ioi (0 : Fin 3), f b = f 1 + f 2 := by
    rw [show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
  have h1 (f : Fin 3 → ℝ) : ∑ b ∈ Finset.Ioi (1 : Fin 3), f b = f 2 := by
    rw [show Finset.Ioi (1 : Fin 3) = {2} by decide, Finset.sum_singleton]
  have h2 (f : Fin 3 → ℝ) : ∑ b ∈ Finset.Ioi (2 : Fin 3), f b = 0 := by
    rw [show Finset.Ioi (2 : Fin 3) = ∅ by decide, Finset.sum_empty]
  rw [hU]
  simp only [uP, e2g, FCP.BFSSFixed52HaffIdentity.Gm, Matrix.of_apply,
    FCP.BFSSFixed52GramRecursion.gram, eval_sum, eval_mul, eval_X, eval_sub, eval_add,
    Fin.sum_univ_three, h0, h1, h2, FCP.BFSSFixed52.trialCoordinates]
  simp only [mul_comm (x.ofLp (_, 1)) (x.ofLp (_, 0)), mul_comm (x.ofLp (_, 2)) (x.ofLp (_, 0)),
    mul_comm (x.ofLp (_, 2)) (x.ofLp (_, 1))]
  ring

/-- The mass bridge for the native Gaussian trial `originalGaussianTrial M v`, any `M`, `v`.
`literalMass` is the instance `M = pairedAlgebraData`, `v = originalFixed52Seed`. -/
theorem gaussian_mass_bridge (M : OAI.BFSSQuantum.AlgebraData 2) (v : Fermion2) (N : ℝ)
    (hO5 : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair (FCP.BFSSFixed52.invariantS ∘ FCP.BFSSFixed52.trialCoordinates)
        (FCP.BFSSFixed52.invariantU ∘ FCP.BFSSFixed52.trialCoordinates)
        (FCP.BFSSFixed52.originalTrialCore M v) l r x = N * massPoly l r x) :
    (∫ X : OAI.BFSSQuantum.Boson 2, ‖FCP.BFSSFixed52.originalGaussianTrial M v X‖ ^ 2) =
      N * massLoc :=
  mass_bridge _ _ _ N hO5

end

#print axioms sum_comm
#print axioms norm_sq_expand
#print axioms term_integral
#print axioms mass_term
#print axioms mass_bridge
#print axioms native_s
#print axioms native_u
#print axioms gaussian_mass_bridge

end FCP.BFSSFixed52MassBridge
