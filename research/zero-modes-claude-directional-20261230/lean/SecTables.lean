import CoreTools
import ConsumerNT
import BFSSFixed52NativeABridge

/-! LOCAL CANDIDATE, not qualified. The section records from the core tables, for `ν`, `t` and `v`.

`Nv_every`, `Tv_every`, `Vv_every`: the tables `nC, tC, vC` hold for all ordered pairs of the twelve cores (wrong parities vanish). `nu_sec`, `t_sec`, `v_sec`:
the section forms are the lists `nS, tS, vS`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.DirTables
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.MatField FCP.LineRule FCP.WardDiag FCP.PairCov
open FCP.PureRecords FCP.MixedRecords FCP.HigherMoments FCP.InvariantPowers FCP.SeedMoments FCP.PotOp FCP.CoreShape FCP.QuarticForm FCP.DiagonalForm FCP.SectionParity FCP.BetaParity FCP.ConsumerBridge
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps
open FCP.TriangleGauge (sp)
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-! ### Wrong parities -/
theorem mon_neg {n : ℕ} {f : (Fin 3 → ℝ) → ℝ} (h : f ∈ Mon n) (σ : Fin 3 → ℝ) : f (-σ) = (-1) ^ n * f σ := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha, hb]; ring
  | smul r a _ ha => rw [Pi.smul_apply, Pi.smul_apply, ha, smul_eq_mul, smul_eq_mul]; ring
  | mem a ha =>
    obtain ⟨⟨i, j, k⟩, ht, rfl⟩ := ha
    dsimp only at ht; rw [← ht]; unfold mn; simp only [Pi.neg_apply]
    rw [neg_pow (σ 0), neg_pow (σ 1), neg_pow (σ 2), pow_add, pow_add]; ring
theorem odd_zero {M : Pt → M3} (H : MF M) {n : ℕ} (hn : n % 2 = 1) (h : (fun σ => M (lit σ) 0 0) ∈ Mon n) (σ : Fin 3 → ℝ) : M (lit σ) 0 0 = 0 := by
  have a := mon_neg h σ
  have b : M (lit (-σ)) 0 0 = M (lit σ) 0 0 := lit_signs (H.row 0 0) fun i => by simp
  rw [(Nat.odd_iff.mpr hn).neg_one_pow] at a
  linarith
theorem evn_iff (a b : Co2) : evn a b = true ↔ (dgr a + dgr b) % 2 = 0 := by
  unfold evn dgr; rw [decide_eq_true_eq]
  obtain ⟨f, p⟩ := a; obtain ⟨g, q⟩ := b
  cases f <;> cases g <;> simp only [d0, Family.degree] <;> omega
theorem Nv_odd {a b : Co2} (e : ¬ evn a b = true) (hb : 1 ≤ dgr b) : Nv a b [] := fun σ => by
  rw [evn_iff] at e
  obtain ⟨n, hn⟩ : ∃ n, dgr b = n + 1 := ⟨dgr b - 1, by omega⟩
  have t := rp_mon (cr_mon a) (vmon_step (ContinuousLinearMap.id ℂ _) 0 (dcr_mon b hn))
  have H := cof_MF (gn_Co (cr_cont a) (cr_growth b) (core_cov a.1 a.2) (core_cov b.1 b.2) (FCP.ConsumerNT.core_GC a.1 a.2) (FCP.ConsumerNT.core_GC b.1 b.2))
  have h := odd_zero H (n := dgr a + (n + 1)) (by omega) ((congrArg (· ∈ Mon (dgr a + (n + 1))) (funext fun σ => by rw [cof_lit']; exact (rp_smul_right _ _ _).symm)).mpr t) σ
  rw [cof_lit'] at h; exact h
theorem Tv_odd {a b : Co2} (e : ¬ evn a b = true) : Tv a b [] := fun σ => by
  rw [evn_iff] at e
  have t := tdot_mon th (cr_mon a) (cr_mon b)
  have H := cof_MF (gt_Co (cr_cont a) (cr_cont b) (core_cov a.1 a.2) (core_cov b.1 b.2) (FCP.ConsumerNT.core_GC a.1 a.2) (FCP.ConsumerNT.core_GC b.1 b.2))
  have h := odd_zero H (n := dgr a + (dgr b + 1 + 1)) (by omega) ((congrArg (· ∈ Mon (dgr a + (dgr b + 1 + 1))) (funext fun σ => by rw [cof_lit', gt_diag])).mpr t) σ
  rw [cof_lit'] at h; exact h

/-! ### `v`: symmetry and equal parity -/
theorem vf_mon' (a b : Co2) : (fun σ => vf a b (dg σ)) ∈ Mon (dgr a + dgr b + 3) := by
  have e : (fun σ => vf a b (dg σ)) = fun σ => rp (crC a (Lp σ)) (Cd th σ (crC b (Lp σ))) := funext fun σ => by rw [dg_lit (vf_row a b), vf_diag]
  rw [e, Nat.add_assoc]; exact rp_mon (cr_mon a) (Cd_mon th (cr_mon b))
theorem vf_even {a b : Co2} (e : evn a b = true) (x : Pt) : vf a b x = 0 := by
  rw [evn_iff] at e
  exact form_odd (vf_inv a b) (vf_cont a b) (by rw [Nat.even_iff]; omega) (vf_mon' a b) x
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem G3_skew : G3.transpose = -G3 := by
  ext x y; rw [Matrix.transpose_apply, Matrix.neg_apply]; unfold G3
  by_cases h : x.2 = y.2
  · rw [ite_eq_left h.symm, ite_eq_left h, q_skew]; push_cast; rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, neg_zero]
theorem XG_rp {T : FCP.ColourSpin.Idx → V →L[ℂ] V} (hT : Maj T) (a b : V) : rp a (XG T b) = rp (XG T a) b := by
  have h (w : V) : XG T w = FCP.CasimirAlgebra.X (lin T) G3 w := by
    rw [← XG_apply]; unfold FCP.CasimirAlgebra.X; rw [LinearMap.smul_apply, D_lin]; rfl
  rw [h, h]; unfold rp
  rw [FCP.GramAction.X_sym (sym_lin hT.adj) G3_skew (fun x y => by unfold G3; split_ifs <;> simp)]
theorem Cd_rp {T : FCP.ColourSpin.Idx → V →L[ℂ] V} (hT : Maj T) (σ : Fin 3 → ℝ) (a b : V) : rp a (Cd T σ b) = rp b (Cd T σ a) := by
  have e (a b : V) : rp a (Cd T σ b) = 2 * (σ 0 * σ 1 * σ 2) * rp a (XG T b) - ∑ j, σ j * (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 - σ j ^ 2) * rp a (KC T (sp j, j) b) := by
    unfold Cd; rw [sub_eq_add_neg, rp_add_right, rp_neg_right, rp_smul_right, rp_sum_r, XG_apply, ← sub_eq_add_neg]
    simp only [rp_smul_right]
  rw [e, e, XG_rp hT, ReducedTrial.rp_comm (XG T a)]
  refine congrArg₂ _ rfl (sum_congr rfl fun j _ => ?_)
  rw [KC_rp hT, ReducedTrial.rp_comm (KC T (sp j, j) a)]
end Generic
theorem vf_comm (a b : Co2) (x : Pt) : vf a b x = vf b a x := by
  have i : Inv fun x => vf a b x - vf b a x := ⟨fun i j h t x => by rw [(vf_inv a b).row i j h, (vf_inv b a).row i j h], fun i j h t x => by rw [(vf_inv a b).col i j h, (vf_inv b a).col i j h]⟩
  obtain ⟨σ, h, -⟩ := diagonal₃ ((vf_cont a b).sub (vf_cont b a)) i x
  change vf a b (dg σ) - vf b a (dg σ) = vf a b x - vf b a x at h
  rw [dg_lit (vf_row a b), dg_lit (vf_row b a), vf_diag, vf_diag, Cd_rp maj₀, sub_self] at h
  linarith

/-! ### All ordered pairs of cores -/
def Vv (a b : Co2) (L : Poly) : Prop := ∀ x, vf a b x = Real.sqrt 2 * evp L x
theorem deg_pos : ∀ a ∈ cores, 1 ≤ dgr a := by decide +kernel
theorem nC_odd : ∀ a ∈ cores, ∀ b ∈ cores, ¬ evn a b = true → a ≠ b ∧ (a, b) ∉ prs ∧ (b, a) ∉ prs := by decide +kernel
theorem nC_4 {a b : Co2} (n : a ≠ b) (h : ¬ prs.elem (a, b) = true) (h' : ¬ prs.elem (b, a) = true) : nC a b = [] := by unfold nC; rw [ite_eq_right n, ite_eq_right h, ite_eq_right h']
theorem tC_4 {a b : Co2} (h : ¬ prs.elem (a, b) = true) (h' : ¬ prs.elem (b, a) = true) : tC a b = [] := by unfold tC; rw [ite_eq_right h, ite_eq_right h']
theorem split_v : ∀ a ∈ cores, ∀ b ∈ cores, (evn a b = true ∧ vC a b = []) ∨ (even5.elem a = true ∧ a ∈ even5 ∧ b ∈ odd7) ∨ (¬ even5.elem a = true ∧ b ∈ even5 ∧ a ∈ odd7) := by decide +kernel
theorem vC_1 {a b : Co2} (h : even5.elem a = true) : vC a b = vT a b := by unfold vC; rw [ite_eq_left h]
theorem vC_2 {a b : Co2} (h : ¬ even5.elem a = true) : vC a b = vT b a := by unfold vC; rw [ite_eq_right h]
section
attribute [local irreducible] prs nuT tT vT nC tC vC md Dp cores odd7 even5
theorem Nv_every (h : ∀ p ∈ prs, Nv p.1 p.2 (nuT p.1 p.2)) {a b : Co2} (ha : a ∈ cores) (hb : b ∈ cores) : Nv a b (nC a b) := by
  by_cases e : evn a b = true
  · exact Nv_all h ha hb e
  · obtain ⟨n, m, m'⟩ := nC_odd a ha b hb e
    rw [nC_4 n (elem_f m) (elem_f m')]; exact Nv_odd e (deg_pos b hb)
theorem Tv_every (h : ∀ p ∈ prs, Tv p.1 p.2 (tT p.1 p.2)) {a b : Co2} (ha : a ∈ cores) (hb : b ∈ cores) : Tv a b (tC a b) := by
  by_cases e : evn a b = true
  · exact Tv_all h ha hb e
  · obtain ⟨n, m, m'⟩ := nC_odd a ha b hb e
    rw [tC_4 (elem_f m) (elem_f m')]; exact Tv_odd e
theorem Vv_every (h : ∀ a ∈ even5, ∀ b ∈ odd7, ∀ x, vf a b x = Real.sqrt 2 * evp (vT a b) x) {a b : Co2} (ha : a ∈ cores) (hb : b ∈ cores) : Vv a b (vC a b) := fun x => by
  rcases split_v a ha b hb with ⟨e, z⟩ | ⟨n, m, m'⟩ | ⟨n, m, m'⟩
  · rw [z, vf_even e]; exact (mul_zero _).symm
  · rw [vC_1 n]; exact h a m b m' x
  · rw [vC_2 n, vf_comm]; exact h b m a m' x
end

/-! ### Rows and sections -/
theorem val_shR (q : ℚ) (e : Ix) (R : List MRow) (σ : Fin 3 → ℝ) : LineRule.val (shR q e R) σ = q * sm e (lit σ) * LineRule.val R σ := by
  unfold LineRule.val shR; rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  dsimp only [Function.comp_apply]; unfold sm; push_cast; simp only [pow_add]; ring
theorem sm_mul (a b c d : ℕ) (x : Pt) : sm (a + c, b + d, 0) x = sm (a, b, 0) x * sm (c, d, 0) x := by unfold sm; simp only [pow_add, pow_zero, mul_one]; ring
theorem row_sm (ρ : BFSSFixed52.Row) (x : Boson 2) : rowP MP s₀ ρ x = sm (ρ.sPower, ρ.uPower, 0) x.ofLp • crC (rc ρ) x := by
  rw [row_any, FCP.ConsumerNT.sm_eq]; unfold emon; rw [pow_zero, mul_one]; rfl
theorem ev_val (L : Poly) (σ : Fin 3 → ℝ) (q : ℝ) (e : Ix) (R : List MRow) (f : (Ix × ℚ) → List MRow) (h : ∀ m ∈ L, LineRule.val (f m) σ = (m.2 : ℝ) * sm m.1 (lit σ) * q) :
    LineRule.val (L.flatMap f) σ = ev L (Lp σ) * q := by
  rw [val_flat, ev_lit, ← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left fun m hm => h m hm)
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- Derivative of a scalar times a field, first direction. -/
theorem row_line {P Q : EuclideanSpace ℝ (Fin 9 × Fin 3) → V} (hP : P.HasTemperateGrowth) (hQ : Q.HasTemperateGrowth) (e : Ix) (h : ∀ x, P x = sm e x.ofLp • Q x) (σ : Fin 3 → ℝ) (p : V) :
    σ 0 * rp p (dP P (sp 0, (0 : Fin 3)) (Lp σ)) = sm e (lit σ) * (σ 0 * rp p (dP Q (sp 0, (0 : Fin 3)) (Lp σ))) + LineRule.val (Dm e) σ * rp p (Q (Lp σ)) := by
  obtain ⟨d, h1, h2⟩ := sm_deriv e σ
  have a := h1.smul (line hQ σ 0)
  have b := line hP σ 0
  have f : (fun z => P (Lp (Function.update σ 0 z))) = (fun z => sm e (lit (Function.update σ 0 z)) • Q (Lp (Function.update σ 0 z))) := funext fun z => h _
  rw [f] at b
  have u := b.unique a
  rw [u, Function.update_eq_self, rp_add_right, rp_smul_right, rp_smul_right, ← h2]; ring
/-- The same for the commutator form. -/
theorem row_wf (T : FCP.ColourSpin.Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (r : ℝ) (p w : V) : rp p (Wf T σ 0 (r • w)) = r * rp p (Wf T σ 0 w) := by
  rw [← rp_smul_right]; congr 1; unfold Wf Zf; simp only [KC_real, smul_sum, smul_sub]
  refine congrArg₂ _ (sum_congr rfl fun d _ => smul_comm _ _ _) ?_
  rw [map_sum, map_sum, smul_sum]; exact sum_congr rfl fun d _ => by rw [KC_real, KC_real, KC_real]; exact smul_comm _ _ _
def ZC (T : FCP.ColourSpin.Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) : V →L[ℂ] V := ∑ d, (σ d : ℂ) • KC T (sp d, d)
theorem ZC_apply (T : FCP.ColourSpin.Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (w : V) : Zf T σ w = ZC T σ w := by
  unfold Zf ZC; rw [_root_.sum_apply]; exact sum_congr rfl fun d _ => by rw [_root_.smul_apply, Complex.coe_smul]
def WC (T : FCP.ColourSpin.Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (j : Fin 3) : V →L[ℂ] V := ZC T σ ∘L KC T (sp j, j) - KC T (sp j, j) ∘L ZC T σ
theorem WC_apply (T : FCP.ColourSpin.Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (j : Fin 3) (w : V) : Wf T σ j w = WC T σ j w := by
  unfold Wf WC; rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ZC_apply, ZC_apply]
theorem wf_list {I J : Type*} (T : FCP.ColourSpin.Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (j : Fin 3) (L : List I) (R : List J) (a : I → ℝ) (b : J → ℝ) (f : I → V) (g : J → V) :
    rp (lsum L a f) (Wf T σ j (lsum R b g)) = (L.map fun i => (R.map fun k => a i * b k * rp (f i) (Wf T σ j (g k))).sum).sum := by
  rw [WC_apply, clm_list, rp_list]; simp only [WC_apply]
theorem pf_smul (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (γ : Fin 9 → Gm) (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (r r' : ℝ) (p w : V) :
    pf T γ θ x (r • p) (r' • w) = r * r' * pf T γ θ x p w := by
  have a (s) : Ty T s x (r • p) = r • Ty T s x p := by unfold Ty; rw [smul_sum]; exact sum_congr rfl fun d _ => by rw [clm_real, smul_comm]
  have b (s) : Bs γ θ x s (r' • w) = r' • Bs γ θ x s w := by
    unfold Bs Ls; rw [smul_sum]; refine sum_congr rfl fun A _ => ?_
    rw [smul_sum]; exact sum_congr rfl fun b _ => by rw [clm_real, smul_comm]
  unfold pf; rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [a, b, smul_comm Complex.I r', rp_smul_left, rp_smul_right]; ring
end Generic

/-- One pair of rows, `ν`. -/
theorem nu_row {ρ ρ' : BFSSFixed52.Row} (n : Nv (rc ρ) (rc ρ') (nC (rc ρ) (rc ρ'))) (ok : okF ρ.family ρ'.family (ρ.power + ρ'.power) = true) (σ : Fin 3 → ℝ) :
    σ 0 * rp (rowP MP s₀ ρ (Lp σ)) (dP (rowP MP s₀ ρ') (sp 0, (0 : Fin 3)) (Lp σ)) = LineRule.val (nR ρ ρ') σ := by
  have n' := n σ
  rw [gn_dir] at n'
  rw [row_line (rowP_growth MP s₀ ρ') (cr_growth (rc ρ')) (ρ'.sPower, ρ'.uPower, 0) (row_sm ρ'), row_sm ρ, rp_smul_left, rp_smul_left]
  unfold nR; rw [val_append, val_shR, sm_mul, ← n']
  have m := md_eval (a := rc ρ) (b := rc ρ') ok (Lp σ)
  have f := ev_val (md (rc ρ) (rc ρ')) σ (sm (ρ.sPower, ρ.uPower, 0) (lit σ) * LineRule.val (Dm (ρ'.sPower, ρ'.uPower, 0)) σ) (0, 0, 0) []
    (fun m => shR m.2 (ρ.sPower + m.1.1, ρ.uPower + m.1.2.1, m.1.2.2) (Dm (ρ'.sPower, ρ'.uPower, 0))) (fun m _ => by
      rw [val_shR]; unfold sm; simp only [pow_add, pow_zero, mul_one]; ring)
  rw [f, ← m]; push_cast
  rw [show (Lp σ).ofLp = lit σ from rfl]; ring
/-- One pair of rows, `t`. -/
theorem t_row {ρ ρ' : BFSSFixed52.Row} (n : Tv (rc ρ) (rc ρ') (tC (rc ρ) (rc ρ'))) (σ : Fin 3 → ℝ) :
    σ 0 * ((-1 / 2) * rp (rowP MP s₀ ρ (Lp σ)) (Wf th σ 0 (rowP MP s₀ ρ' (Lp σ)))) = LineRule.val (tR' ρ ρ') σ := by
  have n' := n σ
  rw [gt_diag] at n'
  rw [row_sm ρ, row_sm ρ', row_wf, rp_smul_left]
  unfold tR'; rw [val_shR, sm_mul, ← n']; push_cast
  change σ 0 * ((-1 / 2) * (sm _ (lit σ) * (sm _ (lit σ) * _))) = _
  ring

theorem rowsAt_cores : (secs.all fun l => (FCP.ReducedTrial.rowsAt l).all fun ρ => cores.elem (rc ρ)) = true := by decide +kernel
theorem rc_mem {l : ℕ × ℕ} (hl : l ∈ secs) {ρ : BFSSFixed52.Row} (h : ρ ∈ FCP.ReducedTrial.rowsAt l) : rc ρ ∈ cores := List.elem_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp rowsAt_cores l hl) ρ h)
theorem cc_co (ρ ρ' : BFSSFixed52.Row) : ((cc ρ ρ' : ℚ) : ℝ) = FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' := by unfold cc FCP.ConsumerBridge.co; push_cast; rfl

theorem val_dbl (L R : List BFSSFixed52.Row) (f : BFSSFixed52.Row → BFSSFixed52.Row → List MRow) (g : BFSSFixed52.Row → BFSSFixed52.Row → ℝ) (σ : Fin 3 → ℝ) (c : ℝ)
    (h : ∀ ρ ∈ L, ∀ ρ' ∈ R, c * g ρ ρ' = LineRule.val (f ρ ρ') σ) :
    c * (L.map fun ρ => (R.map fun ρ' => FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' * g ρ ρ').sum).sum = LineRule.val (L.flatMap fun ρ => R.flatMap fun ρ' => sclR (cc ρ ρ') (f ρ ρ')) σ := by
  rw [val_flat, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  rw [val_flat, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_)
  unfold sclR; rw [val_scale, ← h ρ hρ ρ' hρ', cc_co]; ring

section
attribute [local irreducible] prs nuT tT vT nC tC vC md Dp cores nR tR'
theorem nu_sec (h : ∀ p ∈ prs, Nv p.1 p.2 (nuT p.1 p.2)) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (σ : Fin 3 → ℝ) :
    σ 0 * gn (sec MP s₀ l) (sec MP s₀ r) (lit σ) (sp 0, (0 : Fin 3)) = LineRule.val (nS l r) σ := by
  have e : gn (sec MP s₀ l) (sec MP s₀ r) (lit σ) (sp 0, (0 : Fin 3)) = rp (sec MP s₀ l (Lp σ)) (dP (sec MP s₀ r) (sp 0, (0 : Fin 3)) (Lp σ)) := rfl
  rw [e, dP_sec, sec_lsum, rp_list]
  unfold nS
  exact val_dbl _ _ nR (fun ρ ρ' => rp (rowP MP s₀ ρ (Lp σ)) (dP (rowP MP s₀ ρ') (sp 0, (0 : Fin 3)) (Lp σ))) σ (σ 0) fun ρ hρ ρ' hρ' =>
    nu_row (Nv_every h (rc_mem hl hρ) (rc_mem hr hρ')) (by have := List.all_eq_true.mp (List.all_eq_true.mp (okP_get hl hr).1 ρ hρ) ρ' hρ'; rwa [Nat.add_zero] at this) σ
theorem t_sec (h : ∀ p ∈ prs, Tv p.1 p.2 (tT p.1 p.2)) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (σ : Fin 3 → ℝ) :
    σ 0 * gt (sec MP s₀ l) (sec MP s₀ r) (lit σ) (sp 0, (0 : Fin 3)) = LineRule.val (tS l r) σ := by
  rw [gt_diag, sec_lsum, sec_lsum, wf_list, ← mul_assoc]
  unfold tS
  exact val_dbl _ _ tR' (fun ρ ρ' => rp (rowP MP s₀ ρ (Lp σ)) (Wf th σ 0 (rowP MP s₀ ρ' (Lp σ)))) σ (σ 0 * (-1 / 2)) fun ρ hρ ρ' hρ' =>
    (mul_assoc _ _ _).trans (t_row (Tv_every h (rc_mem hl hρ) (rc_mem hr hρ')) σ)
theorem v_row {ρ ρ' : BFSSFixed52.Row} (n : Vv (rc ρ) (rc ρ') (vC (rc ρ) (rc ρ'))) (x : Boson 2) :
    pf Tnn (MP).gamma (MP).theta x (rowP MP s₀ ρ x) (rowP MP s₀ ρ' x) = Real.sqrt 2 * ev (mulM 1 (ρ.sPower + ρ'.sPower) (ρ.uPower + ρ'.uPower) (vC (rc ρ) (rc ρ'))) x := by
  have n' : pf Tnn (MP).gamma (MP).theta x (crC (rc ρ) x) (crC (rc ρ') x) = Real.sqrt 2 * evp (vC (rc ρ) (rc ρ')) x.ofLp := n x.ofLp
  rw [← evp_eq] at n'
  rw [row_sm ρ, row_sm ρ', pf_smul, n', ev_mulM, FCP.ConsumerNT.sm_eq, FCP.ConsumerNT.sm_eq]
  unfold emon; dsimp only; rw [pow_add, pow_add]; push_cast; ring
theorem v_sec (h : ∀ a ∈ even5, ∀ b ∈ odd7, ∀ x, vf a b x = Real.sqrt 2 * evp (vT a b) x) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP s₀) CVn l r x = Real.sqrt 2 * ev (vS l r) x := by
  unfold rowPairY vS; rw [rowsAt_eq, ev_flat, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  rw [ev_flat, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_)
  have k := v_row (Vv_every h (rc_mem hl hρ) (rc_mem hr hρ')) x
  rw [cv_form, rowP_def, rowP_def, k, ev_mulM, ev_mulM]; unfold cc; push_cast; ring
end

#print axioms nu_sec
#print axioms t_sec
#print axioms v_sec
end
end FCP.DirTables
