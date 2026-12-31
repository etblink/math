import SecTB
import ConsumerNTV
import ParityRecords

/-! LOCAL CANDIDATE, not qualified. The `τ` and `β` premises of the O5 consumer from the core tables.

`agTb`: the lists of two sections against the frozen rows, with the side conditions of `SecTB`, checked by the kernel for all pairs of equal parity (`agTb_all`).
**`O5_tau_of`**, **`O5_beta_of`**: all 256 ordered section pairs, `N = 1`, from the statements `TT`, `BB'` for the twelve cores. The factor of `β` is the literal `2`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.SecTB
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.MatField FCP.LineRule FCP.WardDiag FCP.PairCov FCP.GenAct FCP.TauBeta FCP.AngTables
open FCP.PureRecords FCP.MixedRecords FCP.HigherMoments FCP.InvariantPowers FCP.SeedMoments FCP.PotOp FCP.CoreShape FCP.QuarticForm FCP.DiagonalForm FCP.SectionParity FCP.BetaParity FCP.ConsumerBridge FCP.DirTables
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps
open FCP.TriangleGauge (sp)
open FCP.ParityRecords (odd O5_tau_zero O5_beta_zero)
open FCP.BFSSFixed52ChargeIBP (ed)
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-! ### Totals of covariant fields -/
def fT (P Q : Boson 2 → Fermion 2) (x : Pt) : ℝ := gT P Q (WithLp.toLp 2 x)
def fB (P Q : Boson 2 → Fermion 2) (x : Pt) : ℝ := gB Tnn P Q (WithLp.toLp 2 x)
section Fields
variable {P Q : Boson 2 → Fermion 2} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) (hP : Cov P) (hQ : Cov Q) (kP : GC P) (kQ : GC Q)
include gP gQ hP hQ kP kQ
theorem fT_inv : Inv (fT P Q) where
  row := all_planes fun i hi t x => by
    unfold fT; rw [row_iso i hi]
    exact tau_inv gP gQ hP hQ i hi (-t) _
  col _ _ h t y := by
    have k {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : fT P Q (FCP.CoreShape.ht m x) = fT P Q x := by
      unfold fT; rw [half_iso h]
      exact gT_turn gP gQ (Uh m h) (Uh_inner m h) ((GD).boson (hg m h)) (Uh_field kP m h) (Uh_field kQ m h) _
    rw [col_turn h, k (tv_unit h _), k (tv_unit h _)]
theorem fB_inv : Inv (fB P Q) where
  row := all_planes fun i hi t x => by
    unfold fB; rw [row_iso i hi]
    exact beta_inv gQ hP hQ i hi (-t) _
  col _ _ h t y := by
    have k {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : fB P Q (FCP.CoreShape.ht m x) = fB P Q x := by
      unfold fB; rw [half_iso h]
      exact gB_turn (FCP.BFSSFixed52NativeClifford.Tn_adjoint MP) gQ (Uh m h) (Uh_inner m h) ((GD).boson (hg m h)) (Uh_charge m h) (Uh_field kP m h) (Uh_field kQ m h) _
    rw [col_turn h, k (tv_unit h _), k (tv_unit h _)]
end Fields
/-- Equality with a list from diagonal points. -/
theorem all_pts {f : Pt → ℝ} (hf : Inv f) (cf : Continuous f) (L : Poly) (h : ∀ σ : Fin 3 → ℝ, f (lit σ) = evp L (lit σ)) (x : Pt) : f x = evp L x := by
  have i : Inv fun x => f x - evp L x := ⟨fun i j h t x => by rw [hf.row i j h, (evp_inv L).row i j h], fun i j h t x => by rw [hf.col i j h, (evp_inv L).col i j h]⟩
  obtain ⟨σ, e, -⟩ := diagonal₃ (cf.sub (evp_cont L)) i x
  change f (dg σ) - evp L (dg σ) = f x - evp L x at e
  rw [dg_lit (f := f) (fun i j h t y => hf.row i j h t y), dg_lit (f := evp L) (fun i j h t y => (evp_inv L).row i j h t y), h, sub_self] at e
  linarith

/-! ### Sections -/
theorem list_swap {ι I : Type*} (s : Finset ι) (L : List I) (F : ι → I → ℝ) : ∑ e ∈ s, (L.map (F e)).sum = (L.map fun i => ∑ e ∈ s, F e i).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
theorem gT_sec (l r : ℕ × ℕ) (x : Boson 2) : gT (sec MP s₀ l) (sec MP s₀ r) x =
    ((FCP.ReducedTrial.rowsAt l).map fun ρ => ((FCP.ReducedTrial.rowsAt r).map fun ρ' => FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' * gT (rowP MP s₀ ρ) (rowP MP s₀ ρ') x).sum).sum := by
  unfold gT; simp only [dP_sec, rp_list]
  rw [list_swap]; refine congrArg List.sum (List.map_congr_left fun ρ _ => ?_)
  rw [list_swap]; exact congrArg List.sum (List.map_congr_left fun ρ' _ => (mul_sum _ _ _).symm)
theorem gB_sec (l r : ℕ × ℕ) (x : Boson 2) : gB Tnn (sec MP s₀ l) (sec MP s₀ r) x =
    ((FCP.ReducedTrial.rowsAt l).map fun ρ => ((FCP.ReducedTrial.rowsAt r).map fun ρ' => FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' * gB Tnn (rowP MP s₀ ρ) (rowP MP s₀ ρ') x).sum).sum := by
  unfold gB; simp only [dP_sec, clm_list, sec_lsum, rp_list]
  rw [list_swap]; refine congrArg List.sum (List.map_congr_left fun ρ _ => ?_)
  rw [list_swap]; exact congrArg List.sum (List.map_congr_left fun ρ' _ => (mul_sum _ _ _).symm)
def dbl (f : BFSSFixed52.Row → BFSSFixed52.Row → Poly) (l r : ℕ × ℕ) : Poly := (FCP.ReducedTrial.rowsAt l).flatMap fun ρ => (FCP.ReducedTrial.rowsAt r).flatMap fun ρ' => shP (cc ρ ρ') (0, 0, 0) (f ρ ρ')
theorem evp_flat {α : Type*} (A : List α) (f : α → Poly) (x : Pt) : evp (A.flatMap f) x = (A.map fun a => evp (f a) x).sum := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.flatMap_cons, evp_app, ih, List.map_cons, List.sum_cons]
theorem dbl_eq (f : BFSSFixed52.Row → BFSSFixed52.Row → Poly) (g : BFSSFixed52.Row → BFSSFixed52.Row → ℝ) (l r : ℕ × ℕ) (x : Pt)
    (h : ∀ ρ ∈ FCP.ReducedTrial.rowsAt l, ∀ ρ' ∈ FCP.ReducedTrial.rowsAt r, g ρ ρ' = evp (f ρ ρ') x) :
    ((FCP.ReducedTrial.rowsAt l).map fun ρ => ((FCP.ReducedTrial.rowsAt r).map fun ρ' => FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' * g ρ ρ').sum).sum = evp (dbl f l r) x := by
  unfold dbl; rw [evp_flat]
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  rw [evp_flat]; refine congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_)
  rw [evp_shP, h ρ hρ ρ' hρ', cc_co]; unfold sm; simp only [pow_zero, mul_one]

/-! ### Frozen rows -/
/-- Terms with coefficient zero are left out. -/
def nz (L : Poly) : Poly := L.filter fun r => decide (r.2 ≠ 0)
theorem nz_eq (x : Pt) : ∀ L : Poly, evp (nz L) x = evp L x
  | [] => rfl
  | r :: L => by
    unfold nz; rw [List.filter_cons]
    by_cases h : r.2 = 0
    · rw [ite_eq_right (by simp [h]), evp_cons, h, Rat.cast_zero, zero_mul, zero_add]; exact nz_eq x L
    · rw [ite_eq_left (by simp [h]), evp_cons, evp_cons]; exact congrArg _ (nz_eq x L)
/-- Side conditions and lists of one ordered pair of equal parity. -/
def agTb1 (l r : ℕ × ℕ) : Bool := decide ((l.2 + r.2) % 2 = 1) || (((FCP.ReducedTrial.rowsAt l).all fun ρ => (FCP.ReducedTrial.rowsAt r).all fun ρ' => evn (rc ρ) (rc ρ') && rok ρ ρ') &&
  (eqS (mons ((l.2 + r.2) / 2 - 1)) (nz (dbl tcR l r)) (frzL (tauRows l r)) && eqS (mons ((l.2 + r.2) / 2)) (nz (dbl bcR l r)) (shP 2 (0, 0, 0) (frzL (betaRows l r)))))
def agTb (l : ℕ × ℕ) : Bool := secs.all (agTb1 l)
theorem frz_scal (R : List FCP.BFSSFixed52TrialRows.Row) (x : Boson 2) : evp (frzL R) x.ofLp = rowsScal R x := by
  rw [← evp_eq]; unfold ev frzL rowsScal; rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun row _ => by rw [ePoly_eq]; rfl)
theorem evp_eqS {S : List Ix} {L L' : Poly} (h : eqS S L L' = true) (x : Boson 2) : evp L x.ofLp = evp L' x.ofLp := by rw [← evp_eq, ← evp_eq]; exact ev_eqS h x

/-- **O5 `τ` premises** from the core statements. -/
theorem O5_tau_of (ag : ∀ l ∈ secs, agTb l = true) (h : ∀ a ∈ cores, ∀ b ∈ cores, evn a b = true → TT a b) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    tauR Sn Un (originalTrialCore MP s₀) l r x = 1 * rowsScal (tauRows l r) x := by
  have c := List.all_eq_true.mp (ag l hl) r hr
  unfold agTb1 at c; rw [Bool.or_eq_true] at c
  rcases c with c | c
  · exact O5_tau_zero hl hr (of_decide_eq_true c) 1 x
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  have p : ∀ ρ ∈ FCP.ReducedTrial.rowsAt l, ∀ ρ' ∈ FCP.ReducedTrial.rowsAt r, evn (rc ρ) (rc ρ') = true ∧ rok ρ ρ' = true := fun ρ hρ ρ' hρ' => by
    have := List.all_eq_true.mp (List.all_eq_true.mp c.1 ρ hρ) ρ' hρ'; rwa [Bool.and_eq_true] at this
  rw [tauR_eq, one_mul, ← frz_scal, ← evp_eqS c.2.1, nz_eq]
  have ct : Continuous (fT (sec MP s₀ l) (sec MP s₀ r)) := (gT_cont (sec_growth MP s₀ l) (sec_growth MP s₀ r)).comp lp_cont
  refine all_pts (f := fT (sec MP s₀ l) (sec MP s₀ r)) (fT_inv (sec_growth MP s₀ l) (sec_growth MP s₀ r) (FCP.ConsumerNT.sec_Cov l) (FCP.ConsumerNT.sec_Cov r) (FCP.ConsumerNT.sec_GC l) (FCP.ConsumerNT.sec_GC r))
    ct (dbl tcR l r) (fun σ => ?_) x.ofLp
  refine (gT_sec l r (Lp σ)).trans (dbl_eq tcR _ l r (lit σ) fun ρ hρ ρ' hρ' => ?_)
  obtain ⟨e, k⟩ := p ρ hρ ρ' hρ'
  exact tau_row (h _ (rc_mem hl hρ) _ (rc_mem hr hρ') e) (Nv_every N_prs (rc_mem hl hρ) (rc_mem hr hρ')) (Nv_every N_prs (rc_mem hr hρ') (rc_mem hl hρ)) k σ
/-- **O5 `β` premises** from the core statements, with the literal factor two. -/
theorem O5_beta_of (ag : ∀ l ∈ secs, agTb l = true) (h : ∀ a ∈ cores, ∀ b ∈ cores, evn a b = true → BB' a b) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    betaR Sn Un (originalTrialCore MP s₀) Btn l r x = 2 * 1 * rowsScal (betaRows l r) x := by
  have c := List.all_eq_true.mp (ag l hl) r hr
  unfold agTb1 at c; rw [Bool.or_eq_true] at c
  rcases c with c | c
  · exact O5_beta_zero hl hr (of_decide_eq_true c) 1 x
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  have p : ∀ ρ ∈ FCP.ReducedTrial.rowsAt l, ∀ ρ' ∈ FCP.ReducedTrial.rowsAt r, evn (rc ρ) (rc ρ') = true ∧ rok ρ ρ' = true := fun ρ hρ ρ' hρ' => by
    have := List.all_eq_true.mp (List.all_eq_true.mp c.1 ρ hρ) ρ' hρ'; rwa [Bool.and_eq_true] at this
  have e2 : (2 : ℝ) * 1 * rowsScal (betaRows l r) x = evp (shP 2 (0, 0, 0) (frzL (betaRows l r))) x.ofLp := by
    rw [evp_shP, frz_scal]; unfold sm; push_cast; ring
  rw [betaR_eq, e2, ← evp_eqS c.2.2, nz_eq]
  have ct : Continuous (fB (sec MP s₀ l) (sec MP s₀ r)) := by unfold fB; exact gB_cont' Tnn (sec_growth MP s₀ l) (sec_growth MP s₀ r)
  refine all_pts (f := fB (sec MP s₀ l) (sec MP s₀ r)) (fB_inv (sec_growth MP s₀ l) (sec_growth MP s₀ r) (FCP.ConsumerNT.sec_Cov l) (FCP.ConsumerNT.sec_Cov r) (FCP.ConsumerNT.sec_GC l) (FCP.ConsumerNT.sec_GC r))
    ct (dbl bcR l r) (fun σ => ?_) x.ofLp
  refine (gB_sec l r (Lp σ)).trans (dbl_eq bcR _ l r (lit σ) fun ρ hρ ρ' hρ' => ?_)
  obtain ⟨e, k⟩ := p ρ hρ ρ' hρ'
  exact beta_row (h _ (rc_mem hl hρ) _ (rc_mem hr hρ') e) (Tv_every T_prs (rc_mem hl hρ) (rc_mem hr hρ')) k σ

#print axioms O5_tau_of
#print axioms O5_beta_of
end
end FCP.SecTB
