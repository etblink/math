import BFSSFixed52ACommon
import BFSSFixed52CorrExpand

/-! FIXED52 A bridge, part 3 (owner option B): the weight corrections `t`, `β`, `v`.

For any real-linear families `Bt x d` and `CV x`, and differentiable row polynomials,

  `∫ (−(1/16) Σ_d ⟪ψ, Bt_d ∂_d ψ⟫_ℝ − (1/(8√2)) ⟪ψ, CV ψ⟫_ℝ) = N · corrLoc`

(`corr_bridge`), under three O5 hypotheses with one common `N` on all 256 ordered pairs:

* O5 t: the symmetric part of `nuOf x (tR l r)` is `2N · rowsMat (tRows l r)`;
* O5 β: `betaR l r = 2N · rowsScal (betaRows l r)`;
* O5 v: `rowPairY CV l r = √2 N · rowsScal (vRows l r)`.

The audit's factors `1/8` (kind `B`), `−1/8`, `−1/8` are carried by the contribution lists.
Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 2000

namespace FCP.BFSSFixed52ACorr

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52GramInvariants
open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52NativeProfileBinding
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52ProfileGradient FCP.BFSSFixed52KindIntegral FCP.BFSSFixed52GradientKernels
open FCP.BFSSFixed52KindFamily FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52ASplit FCP.BFSSFixed52ACommon FCP.BFSSFixed52CorrExpand

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

/-! ### Computable part -/

def tRows (l r : Sec) : List Row := (rowsOf FCP.BFSSFixed52TrialRows.rec_t false l r).getD []
def betaRows (l r : Sec) : List Row := (rowsOf FCP.BFSSFixed52TrialRows.rec_beta false l r).getD []
def vRows (l r : Sec) : List Row := (rowsOf FCP.BFSSFixed52TrialRows.rec_v true l r).getD []

/-- The `β` and `v` rows carry Gram power `0`. -/
theorem corr_rows_p0 : pairs.all (fun lr => (betaRows lr.1 lr.2).all (fun row => decide (row.2.1 = 0)) &&
    (vRows lr.1 lr.2).all (fun row => decide (row.2.1 = 0))) = true := by decide +kernel

def corrPair (l r : Sec) : List (ℚ × RKey) := tPair l r ++ betaPair l r ++ vPair l r

noncomputable section

theorem corrLoc_eq : corrLoc = assembled (pairs.flatMap fun lr => corrPair lr.1 lr.2) := by
  rw [corrLoc, assembled_flatMap, assembled_flatMap, assembled_flatMap, assembled_flatMap]
  simp only [corrPair, assembled_append, sum_add_map]

theorem p0_beta {l r : Sec} (hlr : (l, r) ∈ pairs) : ∀ row ∈ betaRows l r, row.2.1 = 0 := by
  have h := List.all_eq_true.mp corr_rows_p0 (l, r) hlr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem p0_v {l r : Sec} (hlr : (l, r) ∈ pairs) : ∀ row ∈ vRows l r, row.2.1 = 0 := by
  have h := List.all_eq_true.mp corr_rows_p0 (l, r) hlr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

/-! ### Generic pieces -/

/-- A Gram-power-0 scalar row list, times both profiles. -/
theorem scalar_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (fac : ℚ) (R : List Row)
    (hp : ∀ row ∈ R, row.2.1 = 0) (x : Boson) :
    (fac : ℝ) * (prof l x * prof r x * rowsScal R x) =
      SI (R.flatMap (rowH l.1 r.1 fac .scalar (0, 0, 0) 0)) x := by
  rw [SI, rowH_sum, rowsScal]
  have hrow : ∀ row ∈ R, ((row.2.2 : ℝ) * (fac : ℝ) * ePoly row.1 x *
      ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .scalar l.1 r.1) (row.2.1 + 0) z x *
        kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law) =
      (fac : ℝ) * (prof l x * prof r x) * ((row.2.2 : ℝ) * ePoly row.1 x) := by
    intro row hrow
    rw [hp row hrow, prof_pair hlr]
    simp only [FCP.BFSSFixed52TrialAssembly.expand, combo, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, conMP_scalar_zero]
    push_cast
    ring_nf
  rw [List.map_congr_left hrow, sum_mul_left]
  ring

/-- A kind-`B` matrix coefficient: the right profile's derivative against `F`. -/
theorem Bkind_rows {l r : Sec} (hlr : (l, r) ∈ pairs) (F : Index → ℝ) (R : List Row) (M : ℝ)
    (x : Boson)
    (h : ∀ j k, (nuOf x (fun i j => F (i, j)) j k + nuOf x (fun i j => F (i, j)) k j) / 2 =
      M * rowsMat R x j k) :
    ∑ d : Index, prof l x * dprof r x d * F d =
      -(M * (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x *
        ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .B l.1 r.1) row.2.1 z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law).sum) := by
  have hpt (z : Pair) :
      ((wd r.1).1 * (∑ j : Color, nuOf x (fun i j => F (i, j)) j j) -
        ((wd r.1).1 - (wd l.1).2) * ∑ j : Color, ∑ k : Color, z.2.val j * z.2.val k *
          nuOf x (fun i j => F (i, j)) j k) =
        M * (R.map fun row => (row.2.2 : ℝ) * ePoly row.1 x *
          combo (FCP.BFSSFixed52TrialAssembly.expand .B l.1 r.1) row.2.1 z x).sum := by
    have h1 := B_conM ((wd r.1).1 : ℝ) ((wd l.1).2 : ℝ) z
      (Matrix.of fun j k => nuOf x (fun i j => F (i, j)) j k)
    simp only [Matrix.of_apply] at h1
    have h' : ∀ j k, ((Matrix.of fun j k => nuOf x (fun i j => F (i, j)) j k) j k +
        (Matrix.of fun j k => nuOf x (fun i j => F (i, j)) j k) k j) / 2 = M * rowsMat R x j k := by
      intro j k
      simp only [Matrix.of_apply]
      exact h j k
    rw [h1, conM_symm .trace (Or.inl rfl), conM_symm .vv (Or.inr (Or.inr rfl)), sym_eq h',
      conM_rowsMat, conM_rowsMat]
    simp only [combo_B, mul_sub, sum_sub_map, ← sum_mul_left]
    ring_nf
  have hsum : (∑ d : Index, prof l x * dprof r x d * F d) =
      ∑ i : Fin 9, ∑ j : Color, averaged (wd l.1).1 (wd l.1).2 x *
        averagedD (wd r.1).1 (wd l.1).2 x (EuclideanSpace.single (i, j) 1) *
          (fun i j => F (i, j)) i j := by
    rw [Fintype.sum_prod_type, prof_avg_l]
    simp only [dprof, ed, (pair_widths hlr).2.2.2]
  rw [hsum, val_grad]
  simp_rw [hpt]
  rw [rows_combo_int]

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)
variable (Bt : Boson → Index → Fermion2 →ₗ[ℝ] Fermion2) (CV : Boson → Fermion2 →ₗ[ℝ] Fermion2)

theorem t_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (N : ℝ) (x : Boson)
    (ht : ∀ j k, (nuOf x (fun i j => tR s u core Bt l r x (i, j)) j k +
      nuOf x (fun i j => tR s u core Bt l r x (i, j)) k j) / 2 = 2 * N * rowsMat (tRows l r) x j k) :
    (-1 / 16 : ℝ) * ∑ d : Index, prof l x * dprof r x d * tR s u core Bt l r x d =
      N * SI (tPair l r) x := by
  rw [Bkind_rows hlr _ _ _ x ht, tPair, rowsContribs_aux_aux, SI, rowH_sum, tRows]
  simp only [add_zero]
  have : ∀ row ∈ (rowsOf FCP.BFSSFixed52TrialRows.rec_t false l r).getD [],
      (row.2.2 : ℝ) * ((1 / 8 : ℚ) : ℝ) * ePoly row.1 x *
        ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .B l.1 r.1) row.2.1 z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law =
      (1 / 8 : ℝ) * ((row.2.2 : ℝ) * ePoly row.1 x *
        ∫ z, combo (FCP.BFSSFixed52TrialAssembly.expand .B l.1 r.1) row.2.1 z x *
          kernel (wd l.1).1 (wd l.1).2 (wd r.1).1 z x ∂law.prod law) := fun row _ => by
    push_cast
    ring
  rw [List.map_congr_left this, sum_mul_left]
  ring

theorem beta_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (N : ℝ) (x : Boson)
    (hb : betaR s u core Bt l r x = 2 * N * rowsScal (betaRows l r) x) :
    (-1 / 16 : ℝ) * (prof l x * prof r x * betaR s u core Bt l r x) = N * SI (betaPair l r) x := by
  rw [betaPair, rowsContribs_aux_aux, ← betaRows, ← scalar_piece hlr _ _ (p0_beta hlr), hb]
  push_cast
  ring

theorem v_piece {l r : Sec} (hlr : (l, r) ∈ pairs) (N : ℝ) (x : Boson)
    (hv : rowPairY s u core CV l r x = Real.sqrt 2 * N * rowsScal (vRows l r) x) :
    (-1 / (8 * Real.sqrt 2) : ℝ) * (prof l x * prof r x * rowPairY s u core CV l r x) =
      N * SI (vPair l r) x := by
  rw [vPair, rowsContribs_aux_aux, ← vRows, ← scalar_piece hlr _ _ (p0_v hlr), hv]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Correction bridge.** -/
theorem corr_bridge (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ)) (N : ℝ)
    (ht : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuOf x (fun i j => tR s u core Bt l r x (i, j)) j k +
        nuOf x (fun i j => tR s u core Bt l r x (i, j)) k j) / 2 = 2 * N * rowsMat (tRows l r) x j k)
    (hb : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      betaR s u core Bt l r x = 2 * N * rowsScal (betaRows l r) x)
    (hv : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY s u core CV l r x = Real.sqrt 2 * N * rowsScal (vRows l r) x) :
    Integrable (fun x => (-1 / 16 : ℝ) * ∑ d : Index,
        inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
          (Bt x d (fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d))) +
      (-1 / (8 * Real.sqrt 2) : ℝ) *
        inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
          (CV x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x))) ∧
    (∫ x, (-1 / 16 : ℝ) * ∑ d : Index,
        inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
          (Bt x d (fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d))) +
      (-1 / (8 * Real.sqrt 2) : ℝ) *
        inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
          (CV x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x))) =
      N * corrLoc := by
  have hpt (x : Boson) : (-1 / 16 : ℝ) * ∑ d : Index,
        inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
          (Bt x d (fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d))) +
      (-1 / (8 * Real.sqrt 2) : ℝ) *
        inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
          (CV x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)) =
      (pairs.map fun lr => N * SI (corrPair lr.1 lr.2) x).sum := by
    rw [corr_expand s u core Bt hdiff, pair_expand s u core CV, ← sum_mul_left, ← sum_mul_left,
      ← sum_add_map]
    refine congrArg List.sum (List.map_congr_left fun lr hlr => ?_)
    obtain ⟨l, r⟩ := lr
    obtain ⟨hl, hr⟩ := mem_pairs hlr
    have h1 := t_piece s u core Bt hlr N x (ht l hl r hr x)
    have h2 := beta_piece s u core Bt hlr N x (hb l hl r hr x)
    have h3 := v_piece s u core CV hlr N x (hv l hl r hr x)
    simp only [corrPair, SI, List.map_append, List.sum_append] at h1 h2 h3 ⊢
    linear_combination h1 + h2 + h3
  have hint : ∀ lr ∈ pairs, Integrable (fun x => N * SI (corrPair lr.1 lr.2) x) ∧
      (∫ x, N * SI (corrPair lr.1 lr.2) x) = N * assembled (corrPair lr.1 lr.2) := by
    intro lr hlr
    obtain ⟨l, r⟩ := lr
    obtain ⟨hI, hE⟩ := SI_list (corrPair l r) fun ck hck => by
      simp only [corrPair, tPair, betaPair, vPair, rowsContribs_aux_aux, List.mem_append] at hck
      rcases hck with ((h | h) | h) <;> exact rowH_mem hlr h
    exact ⟨hI.const_mul N, by rw [integral_const_mul, hE]⟩
  simp_rw [hpt]
  have hout := integral_list_sum pairs (fun lr x => N * SI (corrPair lr.1 lr.2) x)
    fun lr hlr => (hint lr hlr).1
  refine ⟨hout.1, hout.2.trans ?_⟩
  rw [List.map_congr_left fun lr hlr => (hint lr hlr).2, sum_mul_left, corrLoc_eq, assembled_flatMap]

end

#print axioms corr_rows_p0
#print axioms corr_bridge

end FCP.BFSSFixed52ACorr
