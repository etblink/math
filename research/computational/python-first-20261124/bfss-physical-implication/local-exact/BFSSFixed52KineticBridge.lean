import BFSSFixed52KineticExpand
import BFSSFixed52HSplit

/-! FIXED52 kinetic bridge (owner option B): the kinetic part of the H identity,
`∫ ½ Σ_d ‖∂_d ψ‖² = N · kinLoc`, for the 52-row Gaussian trial with differentiable row
polynomials, under the O5 identities of the mass, `τ` and `ν` families (one common `N`):

* O5 mass: `rowPair l r = N · massPoly l r` (as in the mass bridge);
* O5 τ: `tauR l r = N · Σ_{rows of rec_tau (l,r)} c · sⁱuˡvⁿ`;
* O5 ν: the symmetric part of `ν(l,r)_{jk} = Σᵢ x_{ik} · nuA l r (i, j)` equals
  `N · Σ_{rows of rec_nu (l,r)} c · sⁱuˡvⁿ · (Gᵖ)_{jk}`.

Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 2000

namespace FCP.BFSSFixed52KineticBridge

noncomputable section

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52RequestIntegral FCP.BFSSFixed52HaffIdentity
open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52GramInvariants FCP.BFSSFixed52NativeProfileBinding
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KindIntegral FCP.BFSSFixed52ProfileGradient
open FCP.BFSSFixed52GradientKernels FCP.BFSSFixed52KindFamily FCP.BFSSFixed52KineticExpand
open FCP.BFSSFixed52HSplit

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

/-! ### Computable part -/

def massRows (l r : Sec) : List Row := (rowsOf FCP.BFSSFixed52TrialRows.rec_mass true l r).getD []
def tauRows (l r : Sec) : List Row := (rowsOf FCP.BFSSFixed52TrialRows.rec_tau true l r).getD []
def nuRows (l r : Sec) : List Row := (rowsOf FCP.BFSSFixed52TrialRows.rec_nu false l r).getD []

/-- The mass and `τ` rows carry Gram power `0`. -/
theorem scalar_rows_p0 : pairs.all (fun lr => (massRows lr.1 lr.2).all (fun row => decide (row.2.1 = 0)) &&
    (tauRows lr.1 lr.2).all (fun row => decide (row.2.1 = 0))) = true := by decide +kernel

/-! ### Real side -/

/-- The polynomial `sⁱ uˡ vⁿ` of an exponent triple. -/
def ePoly (e : ℕ × ℕ × ℕ) (x : Boson) : ℝ := eval x.ofLp (sP ^ e.1 * uP ^ e.2.1 * vP ^ e.2.2)

/-- The scalar polynomial of a row list. -/
def rowsScal (R : List Row) (x : Boson) : ℝ := (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x).sum

/-- The matrix polynomial of a row list. -/
def rowsMat (R : List Row) (x : Boson) (j k : Color) : ℝ :=
  (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x * eval x.ofLp ((Gm ^ row.2.1) j k)).sum

theorem eval_keyPoly (k : RKey) (x : Boson) : eval x.ofLp (keyPoly k) = ePoly k.2.2.1 x := rfl

theorem pair_widths {l r : Sec} (hlr : (l, r) ∈ pairs) :
    0 < (wd l.1).2 ∧ (wd l.1).2 ≤ (wd l.1).1 ∧ (wd l.1).2 ≤ (wd r.1).1 ∧ (wd r.1).2 = (wd l.1).2 := by
  obtain ⟨hl, hr⟩ := mem_pairs hlr
  have sl := List.all_eq_true.mp secOK_true l hl
  have sr := List.all_eq_true.mp secOK_true r hr
  simp only [decide_eq_true_eq] at sl sr
  obtain ⟨hb, hba, hlb⟩ := sl
  obtain ⟨-, hrb', hrb⟩ := sr
  exact ⟨hb, hba, by rw [hlb, ← hrb]; exact hrb', by rw [hrb, hlb]⟩

theorem conMP_continuous (κ : Kind) (p : ℕ) (x : Boson) : Continuous fun z : Pair => conMP κ z p x :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (phi_continuous κ i j).mul continuous_const

theorem kernel_continuous (a b c : ℝ) (x : Boson) : Continuous fun z : Pair => kernel a b c z x := by
  unfold kernel profile
  fun_prop

/-- `Ik` factors through the polynomial. -/
theorem Ik_factor (k : RKey) (x : Boson) :
    Ik k x = ePoly k.2.2.1 x *
      ∫ z, conMP k.2.2.2 z k.2.1 x * kernel k.1.1 k.1.2.1 k.1.2.2 z x ∂law.prod law := by
  rw [Ik, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [eval_keyPoly]
  ring

theorem integral_list_sum_μ {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (L : List ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ L, Integrable (f i) μ) :
    (∫ y, (L.map fun i => f i y).sum ∂μ) = (L.map fun i => ∫ y, f i y ∂μ).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hf i List.mem_cons_self)
      (integrable_list_sum _ fun j hj => hf j (List.mem_cons_of_mem _ hj)),
      ih fun j hj => hf j (List.mem_cons_of_mem _ hj)]
where
  integrable_list_sum (L : List ι) (h : ∀ i ∈ L, Integrable (f i) μ) :
      Integrable (fun y => (L.map fun i => f i y).sum) μ := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- A kind combination of Gram-power contractions. -/
def combo (L : List (ℚ × Kind)) (p : ℕ) (z : Pair) (x : Boson) : ℝ :=
  (L.map fun c => (c.1 : ℝ) * conMP c.2 z p x).sum

theorem combo_int (L : List (ℚ × Kind)) (p : ℕ) (a b c : ℝ) (x : Boson) :
    (L.map fun q => (q.1 : ℝ) * ∫ z, conMP q.2 z p x * kernel a b c z x ∂law.prod law).sum =
      ∫ z, combo L p z x * kernel a b c z x ∂law.prod law := by
  have h : (fun z : Pair => combo L p z x * kernel a b c z x) =
      fun z => (L.map fun q => (q.1 : ℝ) * (conMP q.2 z p x * kernel a b c z x)).sum := by
    funext z
    rw [combo, ← sum_mul_right']
    exact congrArg List.sum (List.map_congr_left fun q _ => by ring)
  rw [h, integral_list_sum_μ]
  · exact congrArg List.sum (List.map_congr_left fun q _ => (integral_const_mul _ _).symm)
  · intro q _
    exact integrable_pair (((conMP_continuous q.2 p x).mul (kernel_continuous a b c x)).const_mul _)

/-- A row list's contribution list, summed against `Ik`. -/
theorem rowH_sum {l r : Sec} (fac : ℚ) (tag : Tag) (padd : ℕ) (R : List Row) (x : Boson) :
    (((R.flatMap (rowH l.1 r.1 fac tag (0, 0, 0) padd)).map fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum) =
      (R.map fun row => (row.2.2 : ℝ) * fac * ePoly row.1 x *
        ∫ z, combo (expand tag l.1 r.1) (row.2.1 + padd) z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law).sum := by
  rw [sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun row _ => ?_)
  rw [← combo_int, rowH, List.map_map, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [Function.comp_apply, Ik_factor, rkey, addE, add_zero]
  push_cast
  ring

theorem conMP_scalar_zero (z : Pair) (x : Boson) : conMP .scalar z 0 x = 1 := by
  simp [conMP, phi, Matrix.one_apply]

theorem prof_pair {l r : Sec} (hlr : (l, r) ∈ pairs) (x : Boson) :
    prof l x * prof r x = ∫ z, kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law := by
  have h4 := (pair_widths hlr).2.2.2
  have hr : prof r x = FCP.BFSSFixed52.gaussianProfile ((wd r.1).1, (wd l.1).2) x := by
    rw [← h4]
    rfl
  rw [hr, ← profile_product]
  rfl

theorem p0_mass {l r : Sec} (hlr : (l, r) ∈ pairs) : ∀ row ∈ massRows l r, row.2.1 = 0 := by
  have h := List.all_eq_true.mp scalar_rows_p0 (l, r) hlr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem p0_tau {l r : Sec} (hlr : (l, r) ∈ pairs) : ∀ row ∈ tauRows l r, row.2.1 = 0 := by
  have h := List.all_eq_true.mp scalar_rows_p0 (l, r) hlr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)

/-- The `τ` piece. -/
theorem tau_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (N : ℝ) (x : Boson)
    (htau : tauR s u core l r x = N * rowsScal (tauRows l r) x) :
    (1 / 2 : ℝ) * (prof l x * prof r x * tauR s u core l r x) =
      N * ((tauPair l r).map fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum := by
  rw [tauPair, rowsContribs_H, rowH_sum, htau, rowsScal]
  have hrow : ∀ row ∈ tauRows l r, ((row.2.2 : ℝ) * ((1 / 2 : ℚ) : ℝ) * ePoly row.1 x *
      ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .scalar l.1 r.1) (row.2.1 + 0) z x *
        kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law) =
      (1 / 2 : ℝ) * ((row.2.2 : ℝ) * ePoly row.1 x) * (prof l x * prof r x) := by
    intro row hrow
    rw [p0_tau hlr row hrow, prof_pair hlr]
    simp only [FCP.BFSSFixed52TrialAssembly.expand, combo, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, conMP_scalar_zero]
    push_cast
    ring
  rw [tauRows] at hrow ⊢
  rw [List.map_congr_left hrow, sum_mul_right', sum_mul_left]
  ring

theorem rowsContribs_M (w₁ w₂ : ℕ) (fac : ℚ) (tag : Tag) (shift : ℕ × ℕ × ℕ) (padd : ℕ)
    (rows : List Row) :
    (rowsContribs w₁ w₂ fac tag shift padd .mass rows).1 =
      rows.flatMap (rowH w₁ w₂ fac tag shift padd) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [rowsContribs, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [← ih]
    rfl

theorem massPoly_rows (l r : Sec) (x : Boson) : massPoly l r x = rowsScal (massRows l r) x := by
  rw [massPoly, massPair, rowsContribs_M, sum_flatMap, rowsScal, massRows]
  refine congrArg List.sum (List.map_congr_left fun row _ => ?_)
  simp only [rowH, FCP.BFSSFixed52TrialAssembly.expand, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, rkey, addE, eval_keyPoly]
  push_cast
  ring

theorem combo_BA (w₁ w₂ : ℕ) (z : Pair) (x : Boson) :
    combo (FCP.BFSSFixed52TrialAssembly.expand .BA w₁ w₂) 1 z x =
      BAfun (wd w₁).1 (wd w₁).2 (wd w₂).1 z x := by
  simp only [FCP.BFSSFixed52TrialAssembly.expand, combo, BAfun, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

theorem dprof_sum {l r : Sec} (hlr : (l, r) ∈ pairs) (x : Boson) :
    (∑ d : Index, dprof l x d * dprof r x d) =
      ∫ z, BAfun (wd l.1).1 (wd l.1).2 (wd r.1).1 z x * kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x
        ∂law.prod law := by
  rw [← grad_grad, Fintype.sum_prod_type]
  simp only [dprof, ed, (pair_widths hlr).2.2.2]

/-- The profile-gradient (mass `½ BA`) piece. -/
theorem BA_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (N : ℝ) (x : Boson)
    (hmass : rowPair s u core l r x = N * massPoly l r x) :
    (1 / 2 : ℝ) * ((∑ d : Index, dprof l x d * dprof r x d) * rowPair s u core l r x) =
      N * ((massBAPair l r).map fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum := by
  rw [massBAPair, rowsContribs_H, rowH_sum, hmass, massPoly_rows, rowsScal, dprof_sum hlr]
  have hrow : ∀ row ∈ massRows l r, ((row.2.2 : ℝ) * ((1 / 2 : ℚ) : ℝ) * ePoly row.1 x *
      ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .BA l.1 r.1) (row.2.1 + 1) z x *
        kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law) =
      (1 / 2 : ℝ) * ((row.2.2 : ℝ) * ePoly row.1 x) *
        ∫ z, BAfun (wd l.1).1 (wd l.1).2 (wd r.1).1 z x * kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x
          ∂law.prod law := by
    intro row hrow
    rw [p0_mass hlr row hrow, zero_add]
    simp only [combo_BA]
    push_cast
    ring
  rw [massRows] at hrow ⊢
  rw [List.map_congr_left hrow, sum_mul_right', sum_mul_left]
  ring

/-- The `ν` matrix of an ordered pair: `ν_{jk} = Σᵢ x_{ik} · nuA l r (i, j)`. -/
def nuMat (l r : Sec) (x : Boson) (j k : Color) : ℝ :=
  ∑ i : Fin 9, x (i, k) * nuA s u core l r x (i, j)

theorem nuB_eq (l r : Sec) (x : Boson) (d : Index) :
    nuB s u core l r x d = nuA s u core r l x d := by
  rw [nuB, nuA, sum_comm]
  refine congrArg List.sum (List.map_congr_left fun ρ' _ =>
    congrArg List.sum (List.map_congr_left fun ρ _ => ?_))
  rw [real_inner_comm]
  ring

theorem conM_rowsMat (κ : Kind) (z : Pair) (R : List Row) (N : ℝ) (x : Boson) :
    conM κ z (Matrix.of fun j k => N * rowsMat R x j k) =
      N * (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x * conMP κ z row.2.1 x).sum := by
  rw [conM_eq_sum]
  simp only [Matrix.of_apply, rowsMat, conMP, ← sum_mul_left, Finset.mul_sum, ← list_finset_comm]
  exact congrArg List.sum (List.map_congr_left fun row _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem sym_eq {M : Mat} {R : List Row} {N : ℝ} {x : Boson}
    (h : ∀ j k, (M j k + M k j) / 2 = N * rowsMat R x j k) :
    (1 / 2 : ℝ) • (M + M.transpose) = Matrix.of fun j k => N * rowsMat R x j k := by
  ext j k
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.of_apply]
  rw [← h j k]
  ring

/-- Integrating a row-weighted kind combination against the kernel. -/
theorem rows_combo_int (R : List Row) (L : List (ℚ × Kind)) (N a b c : ℝ) (x : Boson) :
    (∫ z, (N * (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x * combo L row.2.1 z x).sum) *
        kernel a b c z x ∂law.prod law) =
      N * (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x *
        ∫ z, combo L row.2.1 z x * kernel a b c z x ∂law.prod law).sum := by
  have hcombo (p : ℕ) : Continuous fun z : Pair => combo L p z x := by
    unfold combo
    induction L with
    | nil => simpa using continuous_const
    | cons q L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((conMP_continuous q.2 p x).const_mul _).add ih
  have h : (fun z : Pair => (N * (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x *
      combo L row.2.1 z x).sum) * kernel a b c z x) = fun z => (R.map fun row =>
        N * ((row.2.2 : ℝ) * ePoly row.1 x) * (combo L row.2.1 z x * kernel a b c z x)).sum := by
    funext z
    rw [← sum_mul_left, ← sum_mul_right']
    exact congrArg List.sum (List.map_congr_left fun row _ => by ring)
  rw [h, integral_list_sum_μ, ← sum_mul_left]
  · exact congrArg List.sum (List.map_congr_left fun row _ => by rw [integral_const_mul]; ring)
  · intro row _
    exact integrable_pair (((hcombo row.2.1).mul (kernel_continuous a b c x)).const_mul _)

theorem combo_A (w₁ w₂ : ℕ) (p : ℕ) (z : Pair) (x : Boson) :
    combo (FCP.BFSSFixed52TrialAssembly.expand .A w₁ w₂) p z x =
      ((wd w₁).1 : ℝ) * conMP .trace z p x - (((wd w₁).1 : ℝ) - (wd w₁).2) * conMP .uu z p x := by
  simp only [FCP.BFSSFixed52TrialAssembly.expand, combo, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

theorem combo_B (w₁ w₂ : ℕ) (p : ℕ) (z : Pair) (x : Boson) :
    combo (FCP.BFSSFixed52TrialAssembly.expand .B w₁ w₂) p z x =
      ((wd w₂).1 : ℝ) * conMP .trace z p x - (((wd w₂).1 : ℝ) - (wd w₁).2) * conMP .vv z p x := by
  simp only [FCP.BFSSFixed52TrialAssembly.expand, combo, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

theorem sum_sub_map {ι : Type*} (L : List ι) (f g : ι → ℝ) :
    (L.map fun i => f i - g i).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem prof_avg {l r : Sec} (hlr : (l, r) ∈ pairs) (x : Boson) :
    prof r x = averaged (wd r.1).1 (wd l.1).2 x := by
  rw [← (pair_widths hlr).2.2.2]
  exact gaussianProfile_eq _ _ x

theorem prof_avg_l (l : Sec) (x : Boson) : prof l x = averaged (wd l.1).1 (wd l.1).2 x :=
  gaussianProfile_eq _ _ x

/-- The first cross (`−½ ν`, kind `A`) piece. -/
theorem nuA_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (N : ℝ) (x : Boson)
    (hnu : ∀ j k, (nuMat s u core l r x j k + nuMat s u core l r x k j) / 2 =
      N * rowsMat (nuRows l r) x j k) :
    (1 / 2 : ℝ) * ∑ d : Index, dprof l x d * prof r x * nuA s u core l r x d =
      N * ((nuAPair l r).map fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum := by
  set M : Mat := Matrix.of fun j k => nuMat s u core l r x j k with hM
  have hpt (z : Pair) :
      ((wd l.1).1 * (∑ j : Color, nuOf x (fun i j => nuA s u core l r x (i, j)) j j) -
        ((wd l.1).1 - (wd l.1).2) * ∑ j : Color, ∑ k : Color, z.1.val j * z.1.val k *
          nuOf x (fun i j => nuA s u core l r x (i, j)) j k) =
        N * ((nuRows l r).map fun row => (row.2.2 : ℝ) * ePoly row.1 x *
          combo (FCP.BFSSFixed52TrialAssembly.expand .A l.1 r.1) row.2.1 z x).sum := by
    have h1 := A_conM ((wd l.1).1 : ℝ) ((wd l.1).2 : ℝ) z M
    simp only [hM, Matrix.of_apply] at h1
    rw [show (fun i j => nuA s u core l r x (i, j)) = fun i j => nuA s u core l r x (i, j) from rfl]
    change ((wd l.1).1 * (∑ j : Color, nuMat s u core l r x j j) -
        ((wd l.1).1 - (wd l.1).2) * ∑ j : Color, ∑ k : Color, z.1.val j * z.1.val k *
          nuMat s u core l r x j k) = _
    have hnu' : ∀ j k, ((Matrix.of fun j k => nuMat s u core l r x j k) j k +
        (Matrix.of fun j k => nuMat s u core l r x j k) k j) / 2 = N * rowsMat (nuRows l r) x j k := by
      intro j k
      simp only [Matrix.of_apply]
      exact hnu j k
    rw [h1, conM_symm .trace (Or.inl rfl), conM_symm .uu (Or.inr (Or.inl rfl)), sym_eq hnu',
      conM_rowsMat, conM_rowsMat]
    simp only [combo_A, mul_sub, sum_sub_map, ← sum_mul_left]
    ring_nf
  have hsum : (∑ d : Index, dprof l x d * prof r x * nuA s u core l r x d) =
      ∑ i : Fin 9, ∑ j : Color, averagedD (wd l.1).1 (wd l.1).2 x (EuclideanSpace.single (i, j) 1) *
        averaged (wd r.1).1 (wd l.1).2 x * (fun i j => nuA s u core l r x (i, j)) i j := by
    rw [Fintype.sum_prod_type, prof_avg hlr]
    rfl
  rw [hsum, grad_val]
  simp_rw [hpt]
  rw [rows_combo_int, nuAPair, rowsContribs_H, rowH_sum, nuRows]
  rw [nuRows] at hpt
  simp only [add_zero]
  rw [← sum_mul_left]
  have : ∀ row ∈ (rowsOf FCP.BFSSFixed52TrialRows.rec_nu false l r).getD [],
      (row.2.2 : ℝ) * ((-1 / 2 : ℚ) : ℝ) * ePoly row.1 x *
        ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .A l.1 r.1) row.2.1 z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law =
      (-1 / 2 : ℝ) * ((row.2.2 : ℝ) * ePoly row.1 x *
        ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .A l.1 r.1) row.2.1 z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law) := fun row _ => by
    push_cast
    ring
  rw [List.map_congr_left this]
  simp only [sum_mul_left]
  ring

/-- The second cross (`−½ ν` of the swapped pair, kind `B`) piece. -/
theorem nuB_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (N : ℝ) (x : Boson)
    (hnu : ∀ j k, (nuMat s u core r l x j k + nuMat s u core r l x k j) / 2 =
      N * rowsMat (nuRows r l) x j k) :
    (1 / 2 : ℝ) * ∑ d : Index, prof l x * dprof r x d * nuB s u core l r x d =
      N * ((nuBPair l r).map fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum := by
  have hpt (z : Pair) :
      ((wd r.1).1 * (∑ j : Color, nuOf x (fun i j => nuB s u core l r x (i, j)) j j) -
        ((wd r.1).1 - (wd l.1).2) * ∑ j : Color, ∑ k : Color, z.2.val j * z.2.val k *
          nuOf x (fun i j => nuB s u core l r x (i, j)) j k) =
        N * ((nuRows r l).map fun row => (row.2.2 : ℝ) * ePoly row.1 x *
          combo (FCP.BFSSFixed52TrialAssembly.expand .B l.1 r.1) row.2.1 z x).sum := by
    have h1 := B_conM ((wd r.1).1 : ℝ) ((wd l.1).2 : ℝ) z (Matrix.of fun j k => nuMat s u core r l x j k)
    simp only [Matrix.of_apply] at h1
    have hn : (fun i j => nuB s u core l r x (i, j)) = fun i j => nuA s u core r l x (i, j) := by
      funext i j
      exact nuB_eq s u core l r x (i, j)
    rw [hn]
    change ((wd r.1).1 * (∑ j : Color, nuMat s u core r l x j j) -
        ((wd r.1).1 - (wd l.1).2) * ∑ j : Color, ∑ k : Color, z.2.val j * z.2.val k *
          nuMat s u core r l x j k) = _
    have hnu' : ∀ j k, ((Matrix.of fun j k => nuMat s u core r l x j k) j k +
        (Matrix.of fun j k => nuMat s u core r l x j k) k j) / 2 = N * rowsMat (nuRows r l) x j k := by
      intro j k
      simp only [Matrix.of_apply]
      exact hnu j k
    rw [h1, conM_symm .trace (Or.inl rfl), conM_symm .vv (Or.inr (Or.inr rfl)), sym_eq hnu',
      conM_rowsMat, conM_rowsMat]
    simp only [combo_B, mul_sub, sum_sub_map, ← sum_mul_left]
    ring_nf
  have hsum : (∑ d : Index, prof l x * dprof r x d * nuB s u core l r x d) =
      ∑ i : Fin 9, ∑ j : Color, averaged (wd l.1).1 (wd l.1).2 x *
        averagedD (wd r.1).1 (wd l.1).2 x (EuclideanSpace.single (i, j) 1) *
          (fun i j => nuB s u core l r x (i, j)) i j := by
    rw [Fintype.sum_prod_type, prof_avg_l]
    simp only [dprof, ed, (pair_widths hlr).2.2.2]
  rw [hsum, val_grad]
  simp_rw [hpt]
  rw [rows_combo_int, nuBPair, rowsContribs_H, rowH_sum, nuRows]
  simp only [add_zero]
  have : ∀ row ∈ (rowsOf FCP.BFSSFixed52TrialRows.rec_nu false r l).getD [],
      (row.2.2 : ℝ) * ((-1 / 2 : ℚ) : ℝ) * ePoly row.1 x *
        ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .B l.1 r.1) row.2.1 z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law =
      (-1 / 2 : ℝ) * ((row.2.2 : ℝ) * ePoly row.1 x *
        ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .B l.1 r.1) row.2.1 z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law) := fun row _ => by
    push_cast
    ring
  rw [List.map_congr_left this]
  simp only [sum_mul_left]
  ring

/-- `Σ c · Ik` over a contribution list. -/
def SI (L : List (ℚ × RKey)) (x : Boson) : ℝ := (L.map fun ck => (ck.1 : ℝ) * Ik ck.2 x).sum

theorem SI_integral {l r : Sec} (hlr : (l, r) ∈ pairs) (fac : ℚ) (tag : Tag) (padd : ℕ) (R : List Row) :
    Integrable (SI (rowsContribs l.1 r.1 fac tag (0, 0, 0) padd .common R).2.1) ∧
      (∫ x, SI (rowsContribs l.1 r.1 fac tag (0, 0, 0) padd .common R).2.1 x) =
        assembled (rowsContribs l.1 r.1 fac tag (0, 0, 0) padd .common R).2.1 :=
  rows_integral hlr fac tag padd R

/-- **Kinetic bridge.** O5 mass, O5 τ and O5 ν (one common `N`) give
`∫ ½ Σ_d ‖∂_d ψ‖² = N · kinLoc` for the trial with differentiable row polynomials. -/
theorem kinetic_bridge (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ)) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, rowPair s u core l r x = N * massPoly l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR s u core l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat s u core l r x j k + nuMat s u core l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    Integrable (fun x => (1 / 2 : ℝ) * ∑ d : Index,
        ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2) ∧
    (∫ x, (1 / 2 : ℝ) * ∑ d : Index,
        ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2) =
      N * kinLoc := by
  have hpiece : ∀ lr ∈ pairs, ∀ x, (1 / 2 : ℝ) * kinPair s u core lr.1 lr.2 x =
      N * (SI (massBAPair lr.1 lr.2) x + SI (nuAPair lr.1 lr.2) x + SI (nuBPair lr.1 lr.2) x +
        SI (tauPair lr.1 lr.2) x) := by
    intro lr hlr x
    obtain ⟨l, r⟩ := lr
    obtain ⟨hl, hr⟩ := mem_pairs hlr
    have hA := nuA_piece s u core hlr N x (hnu l hl r hr x)
    have hB := nuB_piece s u core hlr N x (hnu r hr l hl x)
    have hBA := BA_piece s u core hlr N x (hmass l hl r hr x)
    have hT := tau_piece s u core hlr N x (htau l hl r hr x)
    simp only [SI, kinPair] at hA hB hBA hT ⊢
    linear_combination hBA + hA + hB + hT
  have hint : ∀ lr ∈ pairs, Integrable (fun x => N * (SI (massBAPair lr.1 lr.2) x +
      SI (nuAPair lr.1 lr.2) x + SI (nuBPair lr.1 lr.2) x + SI (tauPair lr.1 lr.2) x)) ∧
      (∫ x, N * (SI (massBAPair lr.1 lr.2) x + SI (nuAPair lr.1 lr.2) x +
        SI (nuBPair lr.1 lr.2) x + SI (tauPair lr.1 lr.2) x)) =
      N * (assembled (massBAPair lr.1 lr.2) + assembled (nuAPair lr.1 lr.2) +
        assembled (nuBPair lr.1 lr.2) + assembled (tauPair lr.1 lr.2)) := by
    intro lr hlr
    obtain ⟨l, r⟩ := lr
    have h1 := SI_integral hlr (1 / 2) .BA 1 (massRows l r)
    have h2 := SI_integral hlr (-1 / 2) .A 0 (nuRows l r)
    have h3 := SI_integral hlr (-1 / 2) .B 0 (nuRows r l)
    have h4 := SI_integral hlr (1 / 2) .scalar 0 (tauRows l r)
    have i1 : Integrable (SI (massBAPair l r)) := h1.1
    have i2 : Integrable (SI (nuAPair l r)) := h2.1
    have i3 : Integrable (SI (nuBPair l r)) := h3.1
    have i4 : Integrable (SI (tauPair l r)) := h4.1
    have e1 : (∫ x, SI (massBAPair l r) x) = assembled (massBAPair l r) := h1.2
    have e2 : (∫ x, SI (nuAPair l r) x) = assembled (nuAPair l r) := h2.2
    have e3 : (∫ x, SI (nuBPair l r) x) = assembled (nuBPair l r) := h3.2
    have e4 : (∫ x, SI (tauPair l r) x) = assembled (tauPair l r) := h4.2
    refine ⟨(((i1.add i2).add i3).add i4).const_mul N, ?_⟩
    simp only
    rw [integral_const_mul,
      integral_add (f := fun x => SI (massBAPair l r) x + SI (nuAPair l r) x + SI (nuBPair l r) x)
        ((i1.add i2).add i3) i4,
      integral_add (f := fun x => SI (massBAPair l r) x + SI (nuAPair l r) x) (i1.add i2) i3,
      integral_add i1 i2, e1, e2, e3, e4]
  have hpt (x : Boson) : (1 / 2 : ℝ) * ∑ d : Index,
      ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2 =
      (pairs.map fun lr => N * (SI (massBAPair lr.1 lr.2) x + SI (nuAPair lr.1 lr.2) x +
        SI (nuBPair lr.1 lr.2) x + SI (tauPair lr.1 lr.2) x)).sum := by
    rw [kinetic_expand s u core hdiff]
    exact congrArg List.sum (List.map_congr_left fun lr hlr => hpiece lr hlr x)
  simp_rw [hpt]
  refine ⟨(integral_list_sum pairs _ fun lr hlr => (hint lr hlr).1).1, ?_⟩
  rw [(integral_list_sum pairs _ fun lr hlr => (hint lr hlr).1).2]
  rw [List.map_congr_left fun lr hlr => (hint lr hlr).2, kinLoc]
  rw [sum_mul_left, sum_add4]
  simp only [assembled_flatMap]
  ring

end

#print axioms BA_piece
#print axioms nuA_piece
#print axioms nuB_piece
#print axioms tau_piece
#print axioms kinetic_bridge

end FCP.BFSSFixed52KineticBridge
