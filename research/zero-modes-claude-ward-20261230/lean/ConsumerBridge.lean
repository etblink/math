import LowRecords
import BFSSFixed52NativeABridge

/-! LOCAL CANDIDATE, not qualified. From the reduced-trial Gram functions to the premises of the original O5 consumer.

`BFSSFixed52NativeABridge` and `LiteralBoundary` take as hypotheses, for `core = originalTrialCore M v`,
the identities `rowPair = N·massPoly`, `tauR = N·rowsScal tauRows`, `rowPairY … Yn = N·famPoly yPair`,
`betaR … Btn = 2N·rowsScal betaRows`. Here:
* `rowPair_eq`, `tauR_eq`, `rowPairY_eq`, `betaR_eq`: the left sides are `gM`, `gT`, the one-sided Yukawa form
  and `bG` of the literal sections, for all section pairs and every vector `v`;
* `massPoly_eq`, `tau_scal`, `yPoly_eq`, `beta_scal`: the right sides are the frozen polynomials `frz`, for all
  256 ordered pairs;
* `O5_mass`, `O5_tau`, `O5_y`, `O5_beta`: the low-degree premises in the consumer's own form, `N = 1`;
* `O5_beta_of_mass`: the 32 `β` premises with right degree one follow from the mass premises. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.ConsumerBridge
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.LowRecords FCP.LiteralGenerators FCP.FieldPackage
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps
open MvPolynomial

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
abbrev Sc := ℕ × ℕ

/-! ### List sums, for any space -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {I J : Type*}

/-- `Σ b_j g_j` over a list. The scalar action is fixed here once, for a symbolic space. -/
def lsum (R : List J) (b : J → ℝ) (g : J → V) : V := (R.map fun j => b j • g j).sum

theorem lsum_cons (j : J) (R : List J) (b : J → ℝ) (g : J → V) : lsum (j :: R) b g = b j • g j + lsum R b g := by
  unfold lsum; rw [List.map_cons, List.sum_cons]
theorem lsum_nil (b : J → ℝ) (g : J → V) : lsum [] b g = 0 := rfl

theorem rp_list (L : List I) (R : List J) (a : I → ℝ) (b : J → ℝ) (f : I → V) (g : J → V) :
    rp (lsum L a f) (lsum R b g) = (L.map fun i => (R.map fun j => a i * b j * rp (f i) (g j)).sum).sum := by
  have h2 (w : V) : rp w (lsum R b g) = (R.map fun j => b j * rp w (g j)).sum := by
    induction R with
    | nil => rw [lsum_nil]; simp [rp]
    | cons j R ih => rw [lsum_cons, rp_add_right, ih, rp_smul_right, List.map_cons, List.sum_cons]
  induction L with
  | nil => rw [lsum_nil]; simp [rp]
  | cons i L ih =>
    rw [lsum_cons, rp_add_left, ih, List.map_cons, List.sum_cons, rp_smul_left, h2, ← List.sum_map_mul_left]
    simp only [mul_assoc]

theorem clm_list (A : V →L[ℂ] V) (R : List J) (b : J → ℝ) (g : J → V) : A (lsum R b g) = lsum R b fun j => A (g j) := by
  induction R with
  | nil => rw [lsum_nil, lsum_nil, map_zero]
  | cons j R ih => rw [lsum_cons, lsum_cons, map_add, ih, ← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem yv_list (T : FCP.ColourSpin.Idx → V →L[ℂ] V) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (R : List J) (b : J → ℝ) (g : J → V) :
    yv T x (lsum R b g) = lsum R b fun j => yv T x (g j) := by
  have ad (u w : V) : yv T x (u + w) = yv T x u + yv T x w := by rw [yv_H, yv_H, yv_H, map_add, smul_add]
  induction R with
  | nil => rw [lsum_nil, lsum_nil, yv_H, map_zero, smul_zero]
  | cons j R ih => rw [lsum_cons, lsum_cons, ad, ih, yv_real]

theorem dP_list {ι : Type*} [Fintype ι] [DecidableEq ι] (R : List J) (b : J → ℝ) {g : J → EuclideanSpace ℝ ι → V} (hg : ∀ j, (g j).HasTemperateGrowth) (e : ι) (x) :
    dP (fun x => lsum R b fun j => g j x) e x = lsum R b fun j => dP (g j) e x := by
  have d (j) : HasFDerivAt (g j) (fderiv ℝ (g j) x) x := ((hg j).1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h : ∃ D : EuclideanSpace ℝ ι →L[ℝ] V, HasFDerivAt (fun x => lsum R b fun j => g j x) D x ∧ D (FCP.BFSSFixed52ChargeIBP.ed e) = lsum R b fun j => dP (g j) e x := by
    induction R with
    | nil => exact ⟨0, hasFDerivAt_const (𝕜 := ℝ) (0 : V) x, rfl⟩
    | cons j R ih =>
      obtain ⟨D, h1, h2⟩ := ih
      refine ⟨b j • fderiv ℝ (g j) x + D, by simpa only [lsum_cons] using ((d j).fun_const_smul (b j)).fun_add h1, ?_⟩
      rw [_root_.add_apply, h2, lsum_cons]; rfl
  obtain ⟨D, h1, h2⟩ := h
  rw [dP, h1.fderiv, h2]

theorem sum_list {ι : Type*} [Fintype ι] (L : List I) (R : List J) (f : I → J → ι → ℝ) :
    ∑ e, (L.map fun i => (R.map fun j => f i j e).sum).sum = (L.map fun i => (R.map fun j => ∑ e, f i j e).sum).sum := by
  have h (S : List J) (g : J → ι → ℝ) : ∑ e, (S.map fun j => g j e).sum = (S.map fun j => ∑ e, g j e).sum := by
    induction S with
    | nil => simp
    | cons j S ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, h]
theorem gB_list {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] (U : S → ι → V →L[ℂ] V) {p q : EuclideanSpace ℝ ι → V} {x : EuclideanSpace ℝ ι}
    {L : List I} {R : List J} {a : I → ℝ} {b : J → ℝ} {f : I → V} {g : ι → J → V} (hp : p x = lsum L a f) (hq : ∀ e, dP q e x = lsum R b (g e)) :
    gB U p q x = (L.map fun i => (R.map fun j => ∑ e, a i * b j * rp (f i) (Bt U x e (g e j))).sum).sum := by
  unfold gB; rw [hp]; simp only [hq, clm_list, rp_list]; rw [sum_list]
end Generic

/-! ### The left sides -/

theorem inner_rp {ι : Type} [Fintype ι] (p q : EuclideanSpace ℂ ι) : inner ℝ p q = rp p q := real_inner_euclidean p q

theorem rowsAt_eq : FCP.BFSSFixed52MassBridge.rowsAt = FCP.ReducedTrial.rowsAt := rfl

/-- Entrywise comparison of double list sums. -/
theorem double_congr {I : Type*} (L R : List I) {f g : I → I → ℝ} (h : ∀ i j, f i j = g i j) :
    (L.map fun i => (R.map fun j => f i j).sum).sum = (L.map fun i => (R.map fun j => g i j).sum).sum := by
  simp only [h]

theorem rowP_def (v : Fermion 2) (ρ : BFSSFixed52.Row) (x : Boson 2) : rowPolynomial Sn Un (originalTrialCore MP v) ρ x = rowP MP v ρ x := rfl
theorem V_def (v : Fermion 2) (ρ : BFSSFixed52.Row) (x : Boson 2) : V Sn Un (originalTrialCore MP v) ρ x = rowP MP v ρ x := rfl
theorem dV_def (v : Fermion 2) (ρ : BFSSFixed52.Row) (x : Boson 2) (e : SpaceIndex × ColorIndex 2) : dV Sn Un (originalTrialCore MP v) ρ x e = dP (rowP MP v ρ) e x := rfl

/-- Coefficients of the literal rows. -/
def co (ρ : BFSSFixed52.Row) : ℝ := (ρ.coefficient : ℝ)
theorem sec_lsum (v : Fermion 2) (l : Sc) (x : Boson 2) : sec MP v l x = lsum (FCP.ReducedTrial.rowsAt l) co fun ρ => rowP MP v ρ x := rfl

/-- `rowPair` is the mass Gram function of the literal sections. -/
theorem rowPair_eq (v : Fermion 2) (l r : Sc) (x : Boson 2) :
    rowPair Sn Un (originalTrialCore MP v) l r x = gM (sec MP v l) (sec MP v r) x := by
  unfold gM rowPair; rw [sec_lsum, sec_lsum, rp_list, rowsAt_eq]
  exact double_congr _ _ fun i j => by rw [inner_rp, rowP_def, rowP_def]; rfl

theorem dP_sec (v : Fermion 2) (l : Sc) (e : SpaceIndex × ColorIndex 2) (x : Boson 2) :
    dP (sec MP v l) e x = lsum (FCP.ReducedTrial.rowsAt l) co fun ρ => dP (rowP MP v ρ) e x := by
  rw [show sec MP v l = fun x => lsum (FCP.ReducedTrial.rowsAt l) co fun ρ => rowP MP v ρ x from funext (sec_lsum v l)]
  exact dP_list (FCP.ReducedTrial.rowsAt l) co (g := fun ρ => rowP MP v ρ) (rowP_growth MP v) e x

theorem tauR_eq (v : Fermion 2) (l r : Sc) (x : Boson 2) :
    tauR Sn Un (originalTrialCore MP v) l r x = gT (sec MP v l) (sec MP v r) x := by
  unfold gT tauR
  simp only [dP_sec, rp_list]; rw [sum_list, rowsAt_eq]
  exact double_congr _ _ fun i j => Finset.sum_congr rfl fun e _ => by rw [inner_rp, dV_def, dV_def]; rfl

theorem Yn_core (x : Boson 2) (w : Fermion 2) :
    Yn x w = ((1 / Real.sqrt 2 : ℝ) : ℂ) • coreZ (originalTrialK MP) (trialCoordinates x) w := rfl

theorem coreY_vec' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (K : TrialColor → SpaceIndex → V →L[ℂ] V) (y : TrialCoordinates) (w : V) :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • coreZ K y w = coreY (fun a i => (K a i).restrictScalars ℝ) y w := by
  rw [coreY_vec, Complex.coe_smul]

theorem Yn_eq (x : Boson 2) (w : Fermion 2) : Yn x w = yv th x w := by
  rw [Yn_core, coreY_vec', ← FieldPowers.field_eq, Y_literal]

theorem rowPairY_eq (v : Fermion 2) (l r : Sc) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP v) Yn l r x = rp (sec MP v l x) (yv th x (sec MP v r x)) := by
  unfold rowPairY; rw [sec_lsum, sec_lsum, yv_list, rp_list, rowsAt_eq]
  exact double_congr _ _ fun i j => by rw [inner_rp, Yn_eq, rowP_def, rowP_def]; rfl

theorem BtG_rp {N : ℕ} (A : AlgebraData N) (x : Boson N) (e : SpaceIndex × ColorIndex N) (p w : Fermion N) :
    rp p (BtG A x e w) = rp p (Bt (FCP.BFSSFixed52NativeClifford.Tn A) x e w) := by
  rw [← inner_rp, inner_BtG, Bt_rp, mul_assoc]; rfl

theorem bG_list {N : ℕ} (A : AlgebraData N) {I : Type*} {p q : Boson N → Fermion N} {x : Boson N} {L R : List I} {a b : I → ℝ} {f : I → Fermion N}
    {g : SpaceIndex × ColorIndex N → I → Fermion N} (hp : p x = lsum L a f) (hq : ∀ e, dP q e x = lsum R b (g e)) :
    bG A p q x = (L.map fun i => (R.map fun j => ∑ e, a i * b j * rp (f i) (BtG A x e (g e j))).sum).sum := by
  simp only [BtG_rp]
  exact gB_list (FCP.BFSSFixed52NativeClifford.Tn A) hp hq

/-- Named row values, so that the application below unifies syntactically. -/
def rowV (v : Fermion 2) (x : Boson 2) (ρ : BFSSFixed52.Row) : Fermion 2 := rowP MP v ρ x
def rowD (v : Fermion 2) (x : Boson 2) (e : SpaceIndex × ColorIndex 2) (ρ : BFSSFixed52.Row) : Fermion 2 := dP (rowP MP v ρ) e x
theorem sec_rowV (v : Fermion 2) (l : Sc) (x : Boson 2) : sec MP v l x = lsum (FCP.ReducedTrial.rowsAt l) co (rowV v x) := rfl
theorem dP_rowD (v : Fermion 2) (r : Sc) (x : Boson 2) (e : SpaceIndex × ColorIndex 2) : dP (sec MP v r) e x = lsum (FCP.ReducedTrial.rowsAt r) co (rowD v x e) := dP_sec v r e x

theorem V_row (v : Fermion 2) (ρ : BFSSFixed52.Row) (x : Boson 2) : V Sn Un (originalTrialCore MP v) ρ x = rowV v x ρ := rfl
theorem dV_row (v : Fermion 2) (ρ : BFSSFixed52.Row) (x : Boson 2) (e : SpaceIndex × ColorIndex 2) : dV Sn Un (originalTrialCore MP v) ρ x e = rowD v x e ρ := rfl

theorem beta_leaf (v : Fermion 2) (i j : BFSSFixed52.Row) (x : Boson 2) (e : SpaceIndex × ColorIndex 2) :
    (i.coefficient : ℝ) * j.coefficient * inner ℝ (V Sn Un (originalTrialCore MP v) i x) (Btn x e (dV Sn Un (originalTrialCore MP v) j x e)) =
      co i * co j * rp (rowV v x i) (BtG MP x e (rowD v x e j)) := by
  rw [inner_rp, V_row, dV_row, co, co]

theorem betaR_eq (v : Fermion 2) (l r : Sc) (x : Boson 2) :
    betaR Sn Un (originalTrialCore MP v) Btn l r x = bG MP (sec MP v l) (sec MP v r) x := by
  rw [bG_list MP (sec_rowV v l x) (dP_rowD v r x)]; unfold betaR; rw [rowsAt_eq]
  exact double_congr _ _ fun i j => Finset.sum_congr rfl fun e _ => beta_leaf v i j x e

/-! ### The right sides -/

theorem eval_v (x : Boson 2) : eval x.ofLp FCP.BFSSFixed52GramInvariants.vP = detG x := by
  unfold FCP.BFSSFixed52GramInvariants.vP detG
  rw [RingHom.map_det]; congr 1; ext a b
  simp [RingHom.mapMatrix_apply, FCP.BFSSFixed52HaffIdentity.Gm, FCP.BFSSFixed52GramRecursion.gram]

theorem ePoly_eq (e : ℕ × ℕ × ℕ) (x : Boson 2) : ePoly e x = (‖x‖ ^ 2) ^ e.1 * invariantU (trialCoordinates x) ^ e.2.1 * detG x ^ e.2.2 := by
  unfold ePoly; rw [map_mul, map_mul, map_pow, map_pow, map_pow, native_u, eval_v, native_s, s_norm]

theorem scal_frz {recs} {sym : Bool} {l r : Sc} {R : List FCP.BFSSFixed52TrialRows.Row} (h : R = look recs sym l r) (x : Boson 2) :
    rowsScal R x = frz recs sym l r x := by
  rw [h]; unfold rowsScal frz; simp only [ePoly_eq]

theorem key_frz {recs} {l r : Sc} {L : List (ℚ × FCP.BFSSFixed52Assembly.RKey)} (h : (L.map fun ck => (ck.1, ck.2.2.2.1)) = (look recs true l r).map fun row => (row.2.2, row.1)) (x : Boson 2) :
    (L.map fun ck => (ck.1 : ℝ) * eval x.ofLp (keyPoly ck.2)).sum = frz recs true l r x := by
  have e1 : (L.map fun ck => (ck.1 : ℝ) * eval x.ofLp (keyPoly ck.2)) = (L.map fun ck => (ck.1, ck.2.2.2.1)).map fun p => (p.1 : ℝ) * ePoly p.2 x := by
    rw [List.map_map]; rfl
  rw [e1, h, List.map_map]; unfold frz; simp only [Function.comp_def, ePoly_eq]

abbrev secs := FCP.BFSSFixed52TrialRows.sections

theorem all_pairs {P : Sc → Sc → Prop} [∀ l r, Decidable (P l r)] (h : (secs.all fun l => secs.all fun r => decide (P l r)) = true) {l r : Sc} (hl : l ∈ secs) (hr : r ∈ secs) : P l r :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h l hl) r hr)

/-! The consumer's row tables against the frozen records, all 256 ordered pairs (one Boolean evaluation per
family; a single `∀ l ∈ secs, ∀ r ∈ secs, _ ∧ _ ∧ _ ∧ _` exceeded 15 GB). -/
set_option maxRecDepth 100000 in
theorem mass_all : (secs.all fun l => secs.all fun r => decide (((massPair l r).map fun ck => (ck.1, ck.2.2.2.1)) =
    ((look FCP.BFSSFixed52TrialRows.rec_mass true l r).map fun row => (row.2.2, row.1)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem y_all : (secs.all fun l => secs.all fun r => decide (((yPair l r).map fun ck => (ck.1, ck.2.2.2.1)) =
    ((look FCP.BFSSFixed52TrialRows.rec_y true l r).map fun row => (row.2.2, row.1)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tau_all : (secs.all fun l => secs.all fun r => decide (tauRows l r = look FCP.BFSSFixed52TrialRows.rec_tau true l r)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem beta_all : (secs.all fun l => secs.all fun r => decide (betaRows l r = look FCP.BFSSFixed52TrialRows.rec_beta false l r)) = true := by decide +kernel

theorem massPoly_eq {l r : Sc} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) : massPoly l r x = frz FCP.BFSSFixed52TrialRows.rec_mass true l r x :=
  key_frz (all_pairs mass_all hl hr) x
theorem yPoly_eq {l r : Sc} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) : famPoly yPair l r x = frz FCP.BFSSFixed52TrialRows.rec_y true l r x :=
  key_frz (all_pairs y_all hl hr) x
theorem tau_scal {l r : Sc} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) : rowsScal (tauRows l r) x = frz FCP.BFSSFixed52TrialRows.rec_tau true l r x :=
  scal_frz (all_pairs tau_all hl hr) x
theorem beta_scal {l r : Sc} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) : rowsScal (betaRows l r) x = frz FCP.BFSSFixed52TrialRows.rec_beta false l r x :=
  scal_frz (all_pairs beta_all hl hr) x

/-! ### The low-degree O5 premises -/

/-- Ordered pairs covered for mass and `τ`: both of degree one, both of degree two, degrees one and three. -/
def lowPairs : List (Sc × Sc) := [((0, 1), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (0, 1)), ((1, 1), (1, 1)),
  ((0, 2), (0, 2)), ((0, 2), (1, 2)), ((1, 2), (0, 2)), ((1, 2), (1, 2)),
  ((0, 1), (0, 3)), ((0, 1), (1, 3)), ((1, 1), (0, 3)), ((1, 1), (1, 3)),
  ((0, 3), (0, 1)), ((0, 3), (1, 1)), ((1, 3), (0, 1)), ((1, 3), (1, 1))]
/-- Ordered pairs covered for the one-sided Yukawa records. -/
def yLow : List (Sc × Sc) := [((0, 1), (0, 2)), ((0, 1), (1, 2)), ((1, 1), (0, 2)), ((1, 1), (1, 2)),
  ((0, 2), (0, 1)), ((0, 2), (1, 1)), ((1, 2), (0, 1)), ((1, 2), (1, 1))]
/-- Ordered pairs covered for `β`. -/
def bLow : List (Sc × Sc) := [((0, 1), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (0, 1)), ((1, 1), (1, 1)),
  ((0, 3), (0, 1)), ((0, 3), (1, 1)), ((1, 3), (0, 1)), ((1, 3), (1, 1))]

theorem low_cases : ∀ p ∈ lowPairs, (p.1 ∈ secs ∧ p.2 ∈ secs) ∧ ((p.1 ∈ DegreeOne.degOne ∧ p.2 ∈ DegreeOne.degOne) ∨ (p.1 ∈ degTwo ∧ p.2 ∈ degTwo) ∨
    (p.1 ∈ DegreeOne.degOne ∧ p.2 ∈ degThree) ∨ (p.2 ∈ DegreeOne.degOne ∧ p.1 ∈ degThree)) := by decide +kernel
theorem y_cases : ∀ p ∈ yLow, (p.1 ∈ secs ∧ p.2 ∈ secs) ∧ ((p.1 ∈ degTwo ∧ p.2 ∈ DegreeOne.degOne) ∨ (p.2 ∈ degTwo ∧ p.1 ∈ DegreeOne.degOne)) := by decide +kernel
theorem b_cases : ∀ p ∈ bLow, (p.1 ∈ secs ∧ p.2 ∈ secs) ∧ (p.1 ∈ DegreeOne.degOne ∨ p.1 ∈ degThree) ∧ p.2 ∈ DegreeOne.degOne := by decide +kernel
theorem swap_rows : ∀ l ∈ DegreeOne.degOne, ∀ r ∈ degThree, look FCP.BFSSFixed52TrialRows.rec_mass true r l = look FCP.BFSSFixed52TrialRows.rec_mass true l r ∧
    look FCP.BFSSFixed52TrialRows.rec_tau true r l = look FCP.BFSSFixed52TrialRows.rec_tau true l r := by decide +kernel
theorem swap_y : ∀ l ∈ degTwo, ∀ r ∈ DegreeOne.degOne, look FCP.BFSSFixed52TrialRows.rec_y true r l = look FCP.BFSSFixed52TrialRows.rec_y true l r := by decide +kernel

/-- **O5 mass premises**, 16 ordered pairs, in the consumer's form with `N = 1`. -/
theorem O5_mass {p : Sc × Sc} (h : p ∈ lowPairs) (x : Boson 2) :
    rowPair Sn Un (originalTrialCore MP s₀) p.1 p.2 x = 1 * massPoly p.1 p.2 x := by
  obtain ⟨⟨a, b⟩, c⟩ := low_cases p h
  rw [rowPair_eq, massPoly_eq a b]
  rcases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact DegreeOne.mass_identity h1 h2 x
  · exact mass_two h1 h2 x
  · exact mass_cross h1 h2 x
  · rw [gM_symm, mass_cross h1 h2, frz, frz, (swap_rows _ h1 _ h2).1]

/-- **O5 `τ` premises**, 16 ordered pairs. -/
theorem O5_tau {p : Sc × Sc} (h : p ∈ lowPairs) (x : Boson 2) :
    tauR Sn Un (originalTrialCore MP s₀) p.1 p.2 x = 1 * rowsScal (tauRows p.1 p.2) x := by
  obtain ⟨⟨a, b⟩, c⟩ := low_cases p h
  rw [tauR_eq, tau_scal a b]
  rcases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact DegreeOne.tau_identity h1 h2 x
  · exact tau_two h1 h2 x
  · exact tau_cross h1 h2 x
  · rw [gT_symm, tau_cross h1 h2, frz, frz, (swap_rows _ h1 _ h2).2]

/-- **O5 Yukawa premises**, 8 ordered pairs. -/
theorem O5_y {p : Sc × Sc} (h : p ∈ yLow) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP s₀) Yn p.1 p.2 x = 1 * famPoly yPair p.1 p.2 x := by
  obtain ⟨⟨a, b⟩, c⟩ := y_cases p h
  rw [rowPairY_eq, yPoly_eq a b]
  rcases c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (yukawa_side h1 h2 x).2
  · rw [(yukawa_side h1 h2 x).1, frz, frz, swap_y _ h1 _ h2]

/-- **O5 `β` premises**, 8 ordered pairs. -/
theorem O5_beta {p : Sc × Sc} (h : p ∈ bLow) (x : Boson 2) :
    betaR Sn Un (originalTrialCore MP s₀) Btn p.1 p.2 x = 2 * 1 * rowsScal (betaRows p.1 p.2) x := by
  obtain ⟨⟨a, b⟩, c, d⟩ := b_cases p h
  rw [betaR_eq, beta_scal a b, beta_low c d x]; ring

/-- **Ward dependency for the consumer**: for right degree one, each `β` premise follows from the mass premise. -/
theorem O5_beta_of_mass {l r : Sc} (hl : l ∈ secs) (hr : r ∈ DegreeOne.degOne) {N : ℝ} {x : Boson 2}
    (h : rowPair Sn Un (originalTrialCore MP s₀) l r x = N * massPoly l r x) :
    betaR Sn Un (originalTrialCore MP s₀) Btn l r x = 2 * N * rowsScal (betaRows l r) x := by
  have m : ∀ l ∈ secs, l ∈ allSec := by decide
  have m' : ∀ l ∈ DegreeOne.degOne, l ∈ secs := by decide
  rw [rowPair_eq, massPoly_eq hl (m' r hr)] at h
  rw [betaR_eq, beta_scal hl (m' r hr), beta_of_mass (m l hl) hr h]; ring

end

#print axioms rowPair_eq
#print axioms betaR_eq
#print axioms mass_all
#print axioms O5_mass
#print axioms O5_tau
#print axioms O5_y
#print axioms O5_beta
#print axioms O5_beta_of_mass

end FCP.ConsumerBridge
