import HomPoly
import PotNum

/-! LOCAL CANDIDATE, not qualified. The totals `τ` and `β` of two cores as functions of the configuration.

`tt a b x = Σ_e Re ⟪∂_e P_a, ∂_e P_b⟫`, `bb a b x = Σ_e Re ⟪P_a, B_e(x) ∂_e P_b⟫`, `B` the literal correction operator. Both are invariant under all row
planes and colour planes (`tt_inv`, `bb_inv`), continuous, and homogeneous on the diagonal points (`tt_mon`, `bb_mon`). **`t_red`**, **`b_red`**: they
agree with a list of invariants if they do at the integer points of a table. `tt_pt`, `bb_pt`: at diagonal points they are the totals of `FormSym`. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.TauBeta
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.GenAct FCP.HomPoly
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.BetaParity FCP.CoreShape FCP.MatField FCP.PairCov FCP.LineRule FCP.WardDiag FCP.PotOp FCP.BFSSFixed52ChargeIBP FCP.PureRecords
open FCP.BFSSP3AuxHardyG18HBD8 (orbitalPlaneIsometry)
open FCP.TriangleGauge (sp)
open scoped InnerProductSpace

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

theorem al_core (a : Co2) : Al th (crC a) := ⟨cr_growth a, fun _ _ h => core_row a.1 a.2 h, fun _ _ h => core_col a.1 a.2 h⟩

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem gT_turn {P Q : Es → V} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) (U : V →L[ℂ] V) (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) (R : Es ≃ₗᵢ[ℝ] Es)
    (hP : ∀ x, U (P (R x)) = P x) (hQ : ∀ x, U (Q (R x)) = Q x) (x : Es) : gT P Q (R x) = gT P Q x := by
  unfold gT dP
  rw [← trace_iso (fderiv ℝ P (R x)) (fderiv ℝ Q (R x)) R]
  exact sum_congr rfl fun e _ => by rw [← rp_unitary U iU, dP_cov gP U R hP, dP_cov gQ U R hQ]
/-- `β` under an isometry that does not mix the charges. -/
theorem gB_turn {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) {P Q : Es → V} (gQ : Q.HasTemperateGrowth) (U : V →L[ℂ] V) (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ)
    (R : Es ≃ₗᵢ[ℝ] Es) (c : ∀ s y w, U (Ty T s (R y) w) = Ty T s y (U w)) (hP : ∀ x, U (P (R x)) = P x) (hQ : ∀ x, U (Q (R x)) = Q x) (x : Es) : gB T P Q (R x) = gB T P Q x := by
  rw [gB_trace ha, gB_trace ha]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    refine (trace_iso (TyL T s (Ty T s (R x) (P (R x)))) (fderiv ℝ Q (R x)) R).symm.trans ?_
    refine sum_congr rfl fun e _ => ?_
    rw [← rp_unitary U iU, dP_cov gQ U R hQ, TyL_apply, c, c, hP]
  · rw [← rp_unitary U iU, hP, dP_cov gQ U R hQ]
theorem gT_cont {P Q : Es → V} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) : Continuous (gT P Q) :=
  continuous_finsetSum _ fun e _ => cont_rp ((gP.1.continuous_fderiv (by simp)).clm_apply continuous_const) ((gQ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
theorem gB_cont (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) {P Q : Es → V} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) : Continuous (gB T P Q) :=
  continuous_finsetSum _ fun e _ => cont_rp gP.1.continuous ((Ty_cont T e).clm_apply ((gQ.1.continuous_fderiv (by simp)).clm_apply continuous_const))
theorem gB_cont' (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) {P Q : Es → V} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) : Continuous fun y : Pt => gB T P Q (WithLp.toLp 2 y) :=
  (gB_cont T gP gQ).comp lp_cont
/-- `β` with the operator of `FormSym`. -/
theorem gB_bf {κ : Type*} [Fintype κ] {T : FCP.ColourSpin.Idx → V →L[ℂ] V} (hT : Maj T) {U : κ → (Fin 9 × Fin 3) → V →L[ℂ] V} (hU : ∀ d e w, Aop U d e w = (2 : ℂ) • Dv T (FCP.CasimirAlgebra.F d e) w)
    (P Q : Es → V) (x : Es) : gB U P Q x = ∑ e, bf T P Q x (ed e) (ed e) := by
  unfold gB bf dP; exact sum_congr rfl fun e _ => by rw [bt_eq hT hU]
/-- Homogeneity on diagonal points. -/
theorem gT_mon {P Q : Es → V} {m n : ℕ} (hP : P ∈ HM V (m + 1)) (hQ : Q ∈ HM V (n + 1)) : (fun σ => gT P Q (Lp σ)) ∈ Mon (m + n) := by
  unfold gT dP
  have t (e) : (fun σ => rp (fderiv ℝ P (Lp σ) (ed e)) (fderiv ℝ Q (Lp σ) (ed e))) ∈ Mon (m + n) := by
    obtain ⟨-, g, hg, -, h⟩ := hm_deriv e hP
    obtain ⟨-, g', hg', -, h'⟩ := hm_deriv e hQ
    simp only [h, h']; exact rp_mon (hm_diag hg) (hm_diag hg')
  convert (Mon (m + n)).sum_mem (t := univ) fun e _ => t e using 1
  funext σ; rw [Finset.sum_apply]
theorem bf_mon (T : FCP.ColourSpin.Idx → V →L[ℂ] V) {P Q : Es → V} {m n : ℕ} (hP : P ∈ HM V m) (hQ : Q ∈ HM V (n + 1)) : (fun σ => ∑ e, bf T P Q (Lp σ) (ed e) (ed e)) ∈ Mon (m + (n + 1)) := by
  have t (e) : (fun σ => bf T P Q (Lp σ) (ed e) (ed e)) ∈ Mon (m + (n + 1)) := by
    obtain ⟨-, g, hg, -, h⟩ := hm_deriv e hQ
    unfold bf; simp only [h]
    refine rp_mon (hm_diag hP) ?_
    simp only [BB_pt, Fin.sum_univ_three]
    have s (a : Fin 3) : (fun σ => σ a • BB T (e_ (sp a) a) (ed e) (g (Lp σ))) ∈ VMon V (n + 1) := vmon_step (DN T (KB (e_ (sp a) a) (ed e))) a (hm_diag hg)
    exact (VMon V (n + 1)).add_mem ((VMon V (n + 1)).add_mem (s 0) (s 1)) (s 2)
  convert (Mon (m + (n + 1))).sum_mem (t := univ) fun e _ => t e using 1
  funext σ; rw [Finset.sum_apply]
end Generic

/-! ### The cores -/
def tt (a b : Co2) (x : Pt) : ℝ := gT (crC a) (crC b) (WithLp.toLp 2 x)
def bb (a b : Co2) (x : Pt) : ℝ := gB Tnn (crC a) (crC b) (WithLp.toLp 2 x)
theorem cr_hm (a : Co2) : crC a ∈ HM (Fermion 2) (dgr a) :=
  hm_lin (A := Fermion 2 →L[ℝ] Fermion 2) ((ContinuousLinearMap.apply ℝ (Fermion 2) s₀).toLinearMap) (fam_hm (fun a i => (originalTrialK MP a i).restrictScalars ℝ) a.1 a.2)
theorem half_iso {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (y : Pt) : (WithLp.toLp 2 (FCP.CoreShape.ht m y) : Boson 2) = (GD).boson (hg m h) (WithLp.toLp 2 y) := (boson_half h (WithLp.toLp 2 y)).symm
theorem tt_inv (a b : Co2) : Inv (tt a b) where
  row := all_planes fun i hi t x => by
    unfold tt; rw [row_iso i hi]
    exact tau_inv (cr_growth a) (cr_growth b) (core_cov a.1 a.2) (core_cov b.1 b.2) i hi (-t) _
  col _ _ h t y := by
    have k {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : tt a b (FCP.CoreShape.ht m x) = tt a b x := by
      unfold tt; rw [half_iso h]
      exact gT_turn (cr_growth a) (cr_growth b) (Uh m h) (Uh_inner m h) ((GD).boson (hg m h)) (Uh_field (FCP.ConsumerNT.core_GC a.1 a.2) m h) (Uh_field (FCP.ConsumerNT.core_GC b.1 b.2) m h) _
    rw [col_turn h, k (tv_unit h _), k (tv_unit h _)]
theorem bb_inv (a b : Co2) : Inv (bb a b) where
  row := all_planes fun i hi t x => by
    unfold bb; rw [row_iso i hi]
    exact beta_inv (cr_growth b) (core_cov a.1 a.2) (core_cov b.1 b.2) i hi (-t) _
  col _ _ h t y := by
    have k {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : bb a b (FCP.CoreShape.ht m x) = bb a b x := by
      unfold bb; rw [half_iso h]
      exact gB_turn (FCP.BFSSFixed52NativeClifford.Tn_adjoint MP) (cr_growth b) (Uh m h) (Uh_inner m h) ((GD).boson (hg m h)) (Uh_charge m h) (Uh_field (FCP.ConsumerNT.core_GC a.1 a.2) m h) (Uh_field (FCP.ConsumerNT.core_GC b.1 b.2) m h) _
    rw [col_turn h, k (tv_unit h _), k (tv_unit h _)]
theorem tt_cont (a b : Co2) : Continuous (tt a b) := (gT_cont (cr_growth a) (cr_growth b)).comp lp_cont
theorem bb_cont (a b : Co2) : Continuous (bb a b) := by
  unfold bb; exact gB_cont' Tnn (cr_growth a) (cr_growth b)
theorem tt_pt (a b : Co2) (σ : Fin 3 → ℝ) : tt a b (lit σ) = ∑ e, tf (crC a) (crC b) (Lp σ) (ed e) (ed e) := rfl
theorem bb_pt (a b : Co2) (σ : Fin 3 → ℝ) : bb a b (lit σ) = ∑ e, bf th (crC a) (crC b) (Lp σ) (ed e) (ed e) := gB_bf maj₀ FCP.LowRecords.A_literal (crC a) (crC b) (Lp σ)
theorem tt_mon {a b : Co2} {n : ℕ} (h1 : 1 ≤ dgr a) (h2 : 1 ≤ dgr b) (hd : dgr a + dgr b = 2 * n + 2) : (fun σ => tt a b (dg σ)) ∈ Mon (2 * n) := by
  have e : (fun σ => tt a b (dg σ)) = fun σ => gT (crC a) (crC b) (Lp σ) := funext fun σ => dg_lit (f := tt a b) (fun i j h t y => (tt_inv a b).row i j h t y) σ
  have ha := cr_hm a; have hb := cr_hm b
  obtain ⟨p, hp⟩ : ∃ p, dgr a = p + 1 := ⟨dgr a - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, dgr b = q + 1 := ⟨dgr b - 1, by omega⟩
  rw [hp] at ha; rw [hq] at hb
  have t := gT_mon ha hb
  rw [show p + q = 2 * n by omega] at t; rw [e]; exact t
theorem bb_mon {a b : Co2} {n : ℕ} (h2 : 1 ≤ dgr b) (hd : dgr a + dgr b = 2 * n) : (fun σ => bb a b (dg σ)) ∈ Mon (2 * n) := by
  have e : (fun σ => bb a b (dg σ)) = fun σ => ∑ e, bf th (crC a) (crC b) (Lp σ) (ed e) (ed e) := funext fun σ => (dg_lit (f := bb a b) (fun i j h t y => (bb_inv a b).row i j h t y) σ).trans (bb_pt a b σ)
  have hb := cr_hm b
  obtain ⟨q, hq⟩ : ∃ q, dgr b = q + 1 := ⟨dgr b - 1, by omega⟩
  rw [hq] at hb
  have t := bf_mon th (cr_hm a) hb
  rw [show dgr a + (q + 1) = 2 * n by omega] at t; rw [e]; exact t

/-- Agreement with a list from agreement at integer points. -/
theorem list_red {f : Pt → ℝ} (hf : Inv f) (cf : Continuous f) {n : ℕ} (hm : (fun σ => f (dg σ)) ∈ Mon (2 * n)) {L : Poly} (hL : okL n L = true)
    {Z : List P3} {W : List (List ℚ)} (k : tabS n Z W = true) (hz : ∀ X ∈ Z, f (lit (rv X)) = evp L (lit (rv X))) (x : Pt) : f x = evp L x := by
  have i : Inv fun x => f x - evp L x := ⟨fun i j h t x => by rw [hf.row i j h, (evp_inv L).row i j h], fun i j h t x => by rw [hf.col i j h, (evp_inv L).col i j h]⟩
  refine sub_eq_zero.mp (scal_uniq i (cf.sub (evp_cont L)) ?_ k (fun X hX => by rw [hz X hX, sub_self]) x)
  have e : (fun σ => evp L (dg σ)) = fun σ => evp L (lit σ) := funext fun σ => dg_lit (f := evp L) (fun i j h t y => (evp_inv L).row i j h t y) σ
  refine (Mon (2 * n)).sub_mem hm ?_
  rw [e]; exact evp_mon hL
/-- **`τ` of two cores.** -/
theorem t_red {a b : Co2} {n : ℕ} {L : Poly} (h1 : 1 ≤ dgr a) (h2 : 1 ≤ dgr b) (hd : dgr a + dgr b = 2 * n + 2) (hL : okL n L = true) {Z : List P3} {W : List (List ℚ)} (k : tabS n Z W = true)
    (hz : ∀ X ∈ Z, tt a b (lit (rv X)) = evp L (lit (rv X))) (x : Pt) : tt a b x = evp L x := list_red (tt_inv a b) (tt_cont a b) (tt_mon h1 h2 hd) hL k hz x
/-- **`β` of two cores.** -/
theorem b_red {a b : Co2} {n : ℕ} {L : Poly} (h2 : 1 ≤ dgr b) (hd : dgr a + dgr b = 2 * n) (hL : okL n L = true) {Z : List P3} {W : List (List ℚ)} (k : tabS n Z W = true)
    (hz : ∀ X ∈ Z, bb a b (lit (rv X)) = evp L (lit (rv X))) (x : Pt) : bb a b x = evp L x := list_red (bb_inv a b) (bb_cont a b) (bb_mon h2 hd) hL k hz x

#print axioms t_red
#print axioms b_red
#print axioms bb_pt
end
end FCP.TauBeta
