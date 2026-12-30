import FieldPackage
import SecondSquares
import DegreeOne
import BFSSFixed52NativeYukawa

/-! LOCAL CANDIDATE, not qualified. The low-degree source identities of the literal FIXED52 trial, with constant `N = 1`.

* `fourth_moment`: `‖Y(e₈₀)² s‖² = 48512/33`, from the integer certificate `SecondSquares`;
* `mass_two`, `tau_two`: the three mass and three `τ` records of the degree-two sections;
* `mass_cross`, `tau_cross`: the four mass and four `τ` records between degrees one and three;
* `yukawa_low`: the four Yukawa records between degrees one and two;
* `beta_one`: `bG(P, Q) = -16 gM(P, Q)` for every left section `P` and every degree-one right section `Q`;
* `beta_frozen`: the 32 frozen `β` records with right degree one are `-8` times the mass records. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.LowRecords
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators
open FCP.BFSSFixed52ChargeIBP FCP.ColourSpin
open scoped BigOperators

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

/-! ### Combinations, for any space -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dP_two {q r : EuclideanSpace ℝ ι → V} (hq : q.HasTemperateGrowth) (hr : r.HasTemperateGrowth) (b c : ℝ) (e : ι) (x) :
    dP (fun x => b • q x + c • r x) e x = b • dP q e x + c • dP r e x := by
  have h {f : EuclideanSpace ℝ ι → V} (hf : f.HasTemperateGrowth) : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have k : HasFDerivAt (fun x => b • q x + c • r x) _ x := ((h hq).const_smul b).add ((h hr).const_smul c)
  rw [dP, k.fderiv]; rfl

theorem dP_one {q : EuclideanSpace ℝ ι → V} (hq : q.HasTemperateGrowth) (b : ℝ) (e : ι) (x) : dP (fun x => b • q x) e x = b • dP q e x := by
  have k : HasFDerivAt (fun x => b • q x) _ x := ((hq.1.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.const_smul b
  rw [dP, k.fderiv]; rfl

theorem gT_scale {p q : EuclideanSpace ℝ ι → V} (hp : p.HasTemperateGrowth) (hq : q.HasTemperateGrowth) (a b : ℝ) (x) :
    gT (fun x => a • p x) (fun x => b • q x) x = a * b * gT p q x := by
  unfold gT; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [dP_one hp, dP_one hq, rp_smul_left, rp_smul_right]; ring

theorem gT_comb {p q r : EuclideanSpace ℝ ι → V} (hp : p.HasTemperateGrowth) (hq : q.HasTemperateGrowth) (hr : r.HasTemperateGrowth) (a b c : ℝ) (x) :
    gT (fun x => a • p x) (fun x => b • q x + c • r x) x = a * b * gT p q x + a * c * gT p r x := by
  unfold gT; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [dP_one hp, dP_two hq hr, rp_smul_left, rp_add_right, rp_smul_right, rp_smul_right]; ring

theorem gT_symm (p q : EuclideanSpace ℝ ι → V) (x) : gT p q x = gT q p x := Finset.sum_congr rfl fun _ _ => rp_comm _ _
theorem gM_symm (p q : EuclideanSpace ℝ ι → V) (x) : gM p q x = gM q p x := rp_comm _ _

theorem gB_scale {S : Type*} [Fintype S] (U : S → ι → V →L[ℂ] V) (p : EuclideanSpace ℝ ι → V) {q : EuclideanSpace ℝ ι → V} (hq : q.HasTemperateGrowth) (b : ℝ) (x) :
    gB U p (fun x => b • q x) x = b * gB U p q x := by
  unfold gB; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [dP_one hq, ← Complex.coe_smul, map_smul, Complex.coe_smul, rp_smul_right]
theorem KC_Kv (T : Idx → V →L[ℂ] V) (p) (w : V) : KC T p w = Kv T p w := KC_apply T p w
theorem pull (A : V →L[ℂ] V) (r : ℝ) (w : V) : A (r • Complex.I • w) = r • Complex.I • A w := by
  rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul]
theorem norm_pull (r : ℝ) (w : V) : ‖r • Complex.I • Complex.I • w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem anc_norm (T : Idx → V →L[ℂ] V) (v : V) : ‖P₂ T v anc‖ ^ 2 = 1 / 4 * ‖KC T (8, 0) (KC T (8, 0) v)‖ ^ 2 := by
  have k (w : V) : yv T anc w = (1 / Real.sqrt 2) • KC T (8, 0) w := by
    unfold yv
    have : ∀ p, anc p = if p = (8, 0) then (1 : ℝ) else 0 := fun p => by simp [anc]
    simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold P₂ P₁; rw [k, k, KC_real, smul_smul, half, norm_smul, mul_pow]; norm_num
end Generic

/-! ### The literal field -/

/-- **The literal field is `yv`.** -/
theorem Y_literal (x : Boson 2) (w : Fermion 2) : FieldPowers.Y x w = yv th x w := by
  rw [FieldPowers.field_eq]
  unfold coreY coreZ yv
  rw [_root_.smul_apply, _root_.sum_apply, Fintype.sum_prod_type_right]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, KC_Kv]
  exact congrArg _ (K_literal a i w)

theorem core_one (x : Boson 2) : originalTrialCore MP s₀ .S 1 x = P₁ th s₀ x := by
  rw [← FieldPowers.pow_eq, pow_one, Y_literal]; rfl
theorem core_two (x : Boson 2) : originalTrialCore MP s₀ .S 2 x = P₂ th s₀ x := by
  rw [← FieldPowers.pow_eq, pow_succ, mul_apply_eq_comp, pow_one, Y_literal, Y_literal]; rfl
theorem core_three (x : Boson 2) : originalTrialCore MP s₀ .S 3 x = P₃ th s₀ x := by
  rw [← FieldPowers.pow_eq, pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, pow_one, Y_literal, Y_literal, Y_literal]; rfl

theorem once_K : originalTrialK MP 0 8 s₀ =
    (1 / Real.sqrt 8072064 : ℝ) • Complex.I • FCP.BFSSMSYPackedCarrier.packedCarrier (packedAxisEight FCP.BFSSFixed52Independent.literalPackedSeed) := by
  unfold FCP.BFSSFixed52Independent.originalFixed52Seed
  rw [← Complex.coe_smul, map_smul, packedAxisEight_original, Complex.coe_smul]

theorem twice_K : originalTrialK MP 0 8 (originalTrialK MP 0 8 s₀) =
    (1 / Real.sqrt 8072064 : ℝ) • Complex.I • Complex.I • FCP.BFSSMSYPackedCarrier.packedCarrier (packedAxisEight (packedAxisEight FCP.BFSSFixed52Independent.literalPackedSeed)) := by
  rw [once_K, pull, packedAxisEight_original]

theorem twice_norm : ‖originalTrialK MP 0 8 (originalTrialK MP 0 8 s₀)‖ ^ 2 = 194048 / 33 := by
  rw [twice_K, norm_pull, FCP.BFSSMSYPackedCarrier.packedCarrier_norm, FCP.SecondSquares.packed_second_norm, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem KC_anchor (w : Fermion 2) : KC th (8, 0) w = originalTrialK MP 0 8 w := by
  rw [KC_Kv, K_literal]

/-- **The fourth anchor moment**: `‖Y(e₈₀)² s‖² = 48512/33`. -/
theorem fourth_moment : ‖P₂ th s₀ anc‖ ^ 2 = 48512 / 33 := by
  rw [anc_norm, KC_anchor, KC_anchor, twice_norm]; norm_num

/-- **The degree-two mass form** at every configuration. -/
theorem form_two (x : Boson 2) : rp (P₂ th s₀ x) (P₂ th s₀ x) = 48512 / 33 * (‖x‖ ^ 2) ^ 2 + 14568 / 11 * invariantU (trialCoordinates x) := by
  rw [m22 maj₀ seed_S seed_C AnchorMoment.seed_unit, fourth_moment]
  have : inU x = invariantU (trialCoordinates x) := rfl
  rw [this]; ring

/-! ### Sections and records -/

abbrev degTwo : List (ℕ × ℕ) := [(0, 2), (1, 2)]
abbrev degThree : List (ℕ × ℕ) := [(0, 3), (1, 3)]
def c₂ (l : ℕ × ℕ) : ℤ := if l = (0, 2) then 4309994777787383152640 else -70481284686307942989824
def c₃ (l : ℕ × ℕ) : ℤ := if l = (0, 3) then -1953359433471240962048 else 15002281848782356217856
def d₃ (l : ℕ × ℕ) : ℤ := if l = (0, 3) then 53255277504715087151104 else -324770963707603646939136

theorem rows_low : rowsAt (0, 2) = [⟨2, .S, 2, 0, 0, 0, 0, 2, 2, 4309994777787383152640⟩] ∧
    rowsAt (1, 2) = [⟨426, .S, 2, 0, 0, 0, 1, 42, 2, -70481284686307942989824⟩] ∧
    rowsAt (0, 3) = [⟨3, .S, 3, 0, 0, 0, 0, 3, 3, -1953359433471240962048⟩, ⟨54, .S, 1, 1, 0, 0, 0, 16, 3, 53255277504715087151104⟩] ∧
    rowsAt (1, 3) = [⟨427, .S, 3, 0, 0, 0, 1, 43, 3, 15002281848782356217856⟩, ⟨478, .S, 1, 1, 0, 0, 1, 56, 3, -324770963707603646939136⟩] := by decide +kernel

theorem row_s {E V : Type*} [AddCommMonoid V] [Module ℝ V] (s u : E → ℝ) (core : Family → ℕ → E → V)
    (r : BFSSFixed52.Row) (hs : r.sPower = 1) (hu : r.uPower = 0) (X : E) :
    rowPolynomial s u core r X = s X • core r.family r.power X := by
  unfold rowPolynomial; rw [hs, hu, pow_zero, pow_one, mul_one]

theorem s_norm (x : Boson 2) : invariantS (trialCoordinates x) = ‖x‖ ^ 2 := by
  rw [← sum_sq, Fintype.sum_prod_type]; unfold invariantS; simp only [pow_two]; rfl

theorem sec_one {l : ℕ × ℕ} (h : l ∈ DegreeOne.degOne) : sec MP s₀ l = fun x => (DegreeOne.cs l : ℝ) • P₁ th s₀ x := by
  funext x; rw [DegreeOne.sec_first h, Y_literal]; rfl

theorem sec_single {l : ℕ × ℕ} {r : BFSSFixed52.Row} {c : ℤ} (hr : rowsAt l = [r]) (hc : r.coefficient = c) {w : Fermion 2} (x : Boson 2)
    (hv : rowP MP s₀ r x = w) : sec MP s₀ l x = (c : ℝ) • w := by
  unfold sec; rw [hr, List.map_singleton, List.sum_singleton, hv, hc]
theorem sec_pair {l : ℕ × ℕ} {r r' : BFSSFixed52.Row} {c c' : ℤ} (hr : rowsAt l = [r, r']) (hc : r.coefficient = c) (hc' : r'.coefficient = c')
    {w w' : Fermion 2} (x : Boson 2) (hv : rowP MP s₀ r x = w) (hv' : rowP MP s₀ r' x = w') : sec MP s₀ l x = (c : ℝ) • w + (c' : ℝ) • w' := by
  unfold sec; rw [hr, List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, hv, hv', hc, hc']

theorem sec_two {l : ℕ × ℕ} (h : l ∈ degTwo) : sec MP s₀ l = fun x => (c₂ l : ℝ) • P₂ th s₀ x := by
  funext x
  rcases List.mem_cons.mp h with e | e
  · subst e; exact sec_single rows_low.1 rfl x ((DegreeOne.row_plain _ _ _ _ rfl rfl x).trans (core_two x))
  · rw [List.mem_singleton] at e
    subst e; exact sec_single rows_low.2.1 rfl x ((DegreeOne.row_plain _ _ _ _ rfl rfl x).trans (core_two x))

theorem sec_three {l : ℕ × ℕ} (h : l ∈ degThree) : sec MP s₀ l = fun x => (c₃ l : ℝ) • P₃ th s₀ x + (d₃ l : ℝ) • rad 1 (P₁ th s₀) x := by
  funext x
  have hs (r : BFSSFixed52.Row) (h1 : r.sPower = 1) (h2 : r.uPower = 0) (h3 : r.family = .S) (h4 : r.power = 1) : rowP MP s₀ r x = rad 1 (P₁ th s₀) x := by
    refine (row_s _ _ _ _ h1 h2 x).trans ?_
    rw [h3, h4, core_one, Function.comp_apply, s_norm]; unfold rad; rw [pow_one]
  rcases List.mem_cons.mp h with e | e
  · subst e; exact sec_pair rows_low.2.2.1 rfl rfl x ((DegreeOne.row_plain _ _ _ _ rfl rfl x).trans (core_three x)) (hs _ rfl rfl rfl rfl)
  · rw [List.mem_singleton] at e
    subst e; exact sec_pair rows_low.2.2.2 rfl rfl x ((DegreeOne.row_plain _ _ _ _ rfl rfl x).trans (core_three x)) (hs _ rfl rfl rfl rfl)

open FCP.BFSSFixed52TrialRows in
theorem frozen_two : ∀ l ∈ degTwo, ∀ r ∈ degTwo,
    look rec_mass true l r = [((2, 0, 0), 0, ((c₂ l * c₂ r : ℤ) : ℚ) * (48512 / 33)), ((0, 1, 0), 0, ((c₂ l * c₂ r : ℤ) : ℚ) * (14568 / 11))] ∧
    look rec_tau true l r = [((1, 0, 0), 0, ((c₂ l * c₂ r : ℤ) : ℚ) * (204160 / 3))] := by decide +kernel

open FCP.BFSSFixed52TrialRows in
theorem frozen_cross : ∀ l ∈ DegreeOne.degOne, ∀ r ∈ degThree,
    look rec_mass true l r = [((2, 0, 0), 0, (DegreeOne.cs l : ℚ) * ((c₃ r : ℚ) * (48512 / 33) + (d₃ r : ℚ) * (80 / 3))), ((0, 1, 0), 0, (DegreeOne.cs l : ℚ) * ((c₃ r : ℚ) * (14568 / 11)))] ∧
    look rec_tau true l r = [((1, 0, 0), 0, (DegreeOne.cs l : ℚ) * ((c₃ r : ℚ) * (159680 / 3) + (d₃ r : ℚ) * (2320 / 3)))] := by decide +kernel

open FCP.BFSSFixed52TrialRows in
theorem frozen_y : ∀ l ∈ degTwo, ∀ r ∈ DegreeOne.degOne,
    look rec_y true l r = [((2, 0, 0), 0, ((c₂ l * DegreeOne.cs r : ℤ) : ℚ) * (48512 / 33)), ((0, 1, 0), 0, ((c₂ l * DegreeOne.cs r : ℤ) : ℚ) * (14568 / 11))] := by decide +kernel

theorem frz_two {recs} {sym : Bool} {l r : ℕ × ℕ} {A B : ℚ} (h : look recs sym l r = [((2, 0, 0), 0, A), ((0, 1, 0), 0, B)]) (x : Boson 2) :
    frz recs sym l r x = A * (‖x‖ ^ 2) ^ 2 + B * invariantU (trialCoordinates x) := by
  rw [frz, h, List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton]; dsimp only; ring
theorem frz_one {recs} {sym : Bool} {l r : ℕ × ℕ} {A : ℚ} (h : look recs sym l r = [((1, 0, 0), 0, A)]) (x : Boson 2) :
    frz recs sym l r x = A * ‖x‖ ^ 2 := by
  rw [frz, h, List.map_singleton, List.sum_singleton]; dsimp only; ring

/-- **Mass, degree two.** -/
theorem mass_two {l r : ℕ × ℕ} (hl : l ∈ degTwo) (hr : r ∈ degTwo) (x : Boson 2) :
    gM (sec MP s₀ l) (sec MP s₀ r) x = 1 * frz FCP.BFSSFixed52TrialRows.rec_mass true l r x := by
  rw [frz_two (frozen_two l hl r hr).1, sec_two hl, sec_two hr, gM, rp_smul_left, rp_smul_right, form_two]; push_cast; ring

/-- **`τ`, degree two.** -/
theorem tau_two {l r : ℕ × ℕ} (hl : l ∈ degTwo) (hr : r ∈ degTwo) (x : Boson 2) :
    gT (sec MP s₀ l) (sec MP s₀ r) x = 1 * frz FCP.BFSSFixed52TrialRows.rec_tau true l r x := by
  rw [frz_one (frozen_two l hl r hr).2, sec_two hl, sec_two hr, gT_scale (P₂_growth th s₀) (P₂_growth th s₀), t22 maj₀ seed_S seed_C AnchorMoment.seed_unit]
  push_cast; ring

/-- **Mass between degrees one and three.** -/
theorem mass_cross {l r : ℕ × ℕ} (hl : l ∈ DegreeOne.degOne) (hr : r ∈ degThree) (x : Boson 2) :
    gM (sec MP s₀ l) (sec MP s₀ r) x = 1 * frz FCP.BFSSFixed52TrialRows.rec_mass true l r x := by
  rw [frz_two (frozen_cross l hl r hr).1, sec_one hl, sec_three hr, gM, rp_smul_left, rp_add_right, rp_smul_right, rp_smul_right,
    m13 maj₀ seed_S seed_C AnchorMoment.seed_unit, form_two, rad, rp_smul_right, n11 maj₀ seed_S seed_C AnchorMoment.seed_unit]
  push_cast; ring

/-- **`τ` between degrees one and three.** -/
theorem tau_cross {l r : ℕ × ℕ} (hl : l ∈ DegreeOne.degOne) (hr : r ∈ degThree) (x : Boson 2) :
    gT (sec MP s₀ l) (sec MP s₀ r) x = 1 * frz FCP.BFSSFixed52TrialRows.rec_tau true l r x := by
  rw [frz_one (frozen_cross l hl r hr).2, sec_one hl, sec_three hr, gT_comb (P₁_growth th s₀) (P₃_growth th s₀) (rad_growth 1 (P₁_growth th s₀)),
    t13 maj₀ seed_S seed_C AnchorMoment.seed_unit, t1s maj₀ seed_S seed_C AnchorMoment.seed_unit]
  push_cast; ring

theorem coreY_vec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (K : TrialColor → SpaceIndex → V →L[ℂ] V) (y : TrialCoordinates) (w : V) :
    coreY (fun a i => (K a i).restrictScalars ℝ) y w = (1 / Real.sqrt 2) • coreZ K y w := by
  unfold coreY coreZ
  rw [_root_.smul_apply]; simp only [_root_.sum_apply, _root_.smul_apply]; rfl

/-- The native Yukawa operator with its factor is the field. -/
theorem Zn_literal (x : Boson 2) (w : Fermion 2) : (1 / Real.sqrt 2) • FCP.BFSSFixed52NativeClifford.Zn MP x w = yv th x w := by
  rw [FCP.BFSSFixed52NativeYukawa.Zn_paired, ← coreY_vec, ← FieldPowers.field_eq, Y_literal]

/-- One-sided Yukawa record: `Re ⟪P_r, Y P_l⟫`, degrees one and two. -/
theorem yukawa_side {l r : ℕ × ℕ} (hl : l ∈ degTwo) (hr : r ∈ DegreeOne.degOne) (x : Boson 2) :
    rp (sec MP s₀ r x) (yv th x (sec MP s₀ l x)) = 1 * frz FCP.BFSSFixed52TrialRows.rec_y true l r x ∧
    rp (sec MP s₀ l x) (yv th x (sec MP s₀ r x)) = 1 * frz FCP.BFSSFixed52TrialRows.rec_y true l r x := by
  have e : rp (P₁ th s₀ x) (yv th x (P₂ th s₀ x)) = rp (P₂ th s₀ x) (P₂ th s₀ x) := m13 maj₀ seed_S seed_C AnchorMoment.seed_unit x
  have e' : yv th x (P₁ th s₀ x) = P₂ th s₀ x := rfl
  rw [frz_two (frozen_y l hl r hr), sec_one hr, sec_two hl]
  constructor
  · rw [yv_real, rp_smul_left, rp_smul_right, e, form_two]; push_cast; ring
  · rw [yv_real, rp_smul_left, rp_smul_right, e', form_two]; push_cast; ring

/-- **The native two-sided Yukawa contraction.** -/
theorem yukawa_low {l r : ℕ × ℕ} (hl : l ∈ degTwo) (hr : r ∈ DegreeOne.degOne) (x : Boson 2) :
    yG MP (sec MP s₀ l) (sec MP s₀ r) x = 1 * (2 * frz FCP.BFSSFixed52TrialRows.rec_y true l r x) := by
  obtain ⟨a, b⟩ := yukawa_side hl hr x
  unfold yG
  rw [mul_add, ← rp_smul_right, ← rp_smul_right, Zn_literal, Zn_literal, a, b]; ring

/-! ### The Ward dependencies -/

theorem A_literal (d e : Fin 9 × Fin 3) (w : Fermion 2) : Aop (FCP.BFSSFixed52NativeClifford.Tn MP) d e w = (2 : ℂ) • Dv th (FCP.CasimirAlgebra.F d e) w := by
  have h : Aop (FCP.BFSSFixed52NativeClifford.Tn MP) d e w = ∑ a : SpinIndex, FCP.BFSSFixed52NativeClifford.Tn MP a d (FCP.BFSSFixed52NativeClifford.Tn MP a e w) := by
    simp [Aop, FCP.BFSSFixed52NativeClifford.Tn_adjoint]
  rw [h]
  simp only [FCP.BFSSFixed52NativeClifford.Tn_Tn_apply]
  rw [← Finset.smul_sum]; refine congrArg _ ?_
  unfold Dv
  have r (α β : Fin 16) : ((∑ a, (MP).gamma d.1 a α * (MP).gamma e.1 a β : ℝ) : ℂ) = (G d.1 * G e.1) α β := by
    have s : ∀ i a b, FCP.ChargeProjectors.e1 i b a = FCP.ChargeProjectors.e1 i a b := FCP.CasimirAlgebra.e1_symm
    rw [Matrix.mul_apply]; push_cast; refine Finset.sum_congr rfl fun a _ => ?_
    rw [eps_gamma, eps_gamma, FCP.ChargeProjectors.γ_entry, FCP.ChargeProjectors.γ_entry d.1 α a, s]
  have t (α β : Fin 16) (a b : Fin 3) : FCP.CasimirAlgebra.F d e (α, a) (β, b) = (G d.1 * G e.1) α β * (if d.2 = a ∧ e.2 = b then 1 else 0) := rfl
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single d.2 (fun a _ ha => Finset.sum_eq_zero fun y _ => by
    rw [show FCP.CasimirAlgebra.F d e (α, a) y = 0 from by rw [show y = (y.1, y.2) from rfl, t, ite_eq_right fun k => ha k.1.symm, mul_zero], zero_smul]) (fun k => absurd (Finset.mem_univ _) k), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single e.2 (fun b _ hb => by rw [t, ite_eq_right fun k => hb k.2.symm, mul_zero, zero_smul]) (fun k => absurd (Finset.mem_univ _) k), t, ite_eq_left ⟨rfl, rfl⟩, mul_one,
    ← r, Complex.ofReal_sum, Finset.sum_smul]
  rfl

/-- **`ℬ(Y s) = -16 Y s` against every left field.** -/
theorem beta_field (p : Boson 2 → Fermion 2) (x : Boson 2) : bG MP p (P₁ th s₀) x = -16 * gM p (P₁ th s₀) x :=
  ward_gB maj₀ seed_S seed_C A_literal p x

/-- **Native Ward dependency**: any left field, right section of degree one. -/
theorem beta_one (p : Boson 2 → Fermion 2) {r : ℕ × ℕ} (hr : r ∈ DegreeOne.degOne) (x : Boson 2) :
    bG MP p (sec MP s₀ r) x = -16 * gM p (sec MP s₀ r) x := by
  rw [sec_one hr]; unfold bG
  rw [gB_scale _ _ (P₁_growth th s₀)]
  have := beta_field p x
  unfold bG at this
  rw [this]; unfold gM; rw [rp_smul_right]; ring

/-- All 16 sections. -/
def allSec : List (ℕ × ℕ) := [0, 1].flatMap fun w => [1, 2, 3, 4, 5, 6, 7, 8].map fun d => (w, d)

open FCP.BFSSFixed52TrialRows in
set_option maxRecDepth 100000 in
theorem beta_rows : ∀ l ∈ allSec, ∀ r ∈ DegreeOne.degOne,
    look rec_beta false l r = (look rec_mass true l r).map fun row => (row.1, row.2.1, -8 * row.2.2) := by decide +kernel

open FCP.BFSSFixed52TrialRows in
theorem beta_count : (allSec.flatMap fun l => DegreeOne.degOne.map fun r => (l, r)).length = 32 ∧
    ((allSec.flatMap fun l => DegreeOne.degOne.map fun r => (l, r)).filter fun p => !(look rec_beta false p.1 p.2).isEmpty).length = 16 := by decide +kernel

/-- **The 32 frozen dependencies.** -/
theorem beta_frozen {l r : ℕ × ℕ} (hl : l ∈ allSec) (hr : r ∈ DegreeOne.degOne) (x : Boson 2) :
    frz FCP.BFSSFixed52TrialRows.rec_beta false l r x = -8 * frz FCP.BFSSFixed52TrialRows.rec_mass true l r x := by
  rw [frz, beta_rows l hl r hr, List.map_map, frz]
  have h (L : List FCP.BFSSFixed52TrialRows.Row) (f g : FCP.BFSSFixed52TrialRows.Row → ℝ) (e : ∀ a, f a = -8 * g a) : (L.map f).sum = -8 * (L.map g).sum := by
    induction L with
    | nil => simp
    | cons a L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, e]; ring
  exact h _ _ _ fun a => by simp only [Function.comp_apply]; push_cast; ring

/-- The `β` identity for a pair follows from its mass identity, with the same constant. -/
theorem beta_of_mass {l r : ℕ × ℕ} (hl : l ∈ allSec) (hr : r ∈ DegreeOne.degOne) {N : ℝ} {x : Boson 2}
    (h : gM (sec MP s₀ l) (sec MP s₀ r) x = N * frz FCP.BFSSFixed52TrialRows.rec_mass true l r x) :
    bG MP (sec MP s₀ l) (sec MP s₀ r) x = N * (2 * frz FCP.BFSSFixed52TrialRows.rec_beta false l r x) := by
  rw [beta_one _ hr, h, beta_frozen hl hr]; ring

theorem look_symm : ∀ l ∈ DegreeOne.degOne, ∀ r ∈ degThree, look FCP.BFSSFixed52TrialRows.rec_mass true r l = look FCP.BFSSFixed52TrialRows.rec_mass true l r := by decide +kernel

/-- The eight unconditional `β` records: left degree one or three. -/
theorem beta_low {l r : ℕ × ℕ} (hl : l ∈ DegreeOne.degOne ∨ l ∈ degThree) (hr : r ∈ DegreeOne.degOne) (x : Boson 2) :
    bG MP (sec MP s₀ l) (sec MP s₀ r) x = 1 * (2 * frz FCP.BFSSFixed52TrialRows.rec_beta false l r x) := by
  have m1 : ∀ l ∈ DegreeOne.degOne, l ∈ allSec := by decide
  have m3 : ∀ l ∈ degThree, l ∈ allSec := by decide
  rcases hl with h | h
  · exact beta_of_mass (m1 l h) hr (DegreeOne.mass_identity h hr x)
  · refine beta_of_mass (m3 l h) hr ?_
    rw [gM_symm, mass_cross hr h, frz, frz, look_symm r hr l h]

end

#print axioms fourth_moment
#print axioms mass_two
#print axioms tau_two
#print axioms mass_cross
#print axioms tau_cross
#print axioms yukawa_low
#print axioms beta_one
#print axioms beta_frozen
#print axioms beta_low

end FCP.LowRecords
