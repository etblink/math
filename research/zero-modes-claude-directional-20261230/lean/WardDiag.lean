import LineRule

/-! LOCAL CANDIDATE, not qualified. The correction operator at a diagonal point, and the shape of the `ν` and `t` entries of two cores.

`bt_diag`: `B_(j,j)(x) = -½ [Z(x), K_j]` at a diagonal point, `Z(x) = Σ σ_d K_d`, from the Ward decomposition of `CasimirAlgebra`.
`nuM a b R`, `tM a b R`: the matrix fields of the cores `a, b` minus a list `R`. **`nu_reduce`**, **`t_reduce`**: they vanish if `R` has the
right trace (Euler's identity; zero for `t`) and the entries agree at the integer points of a table. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.WardDiag
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin FCP.SeedAction
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape FCP.MatField FCP.PairCov FCP.HigherMoments FCP.PureRecords FCP.LineRule FCP.BFSSFixed52ChargeIBP
open FCP.TriangleGauge (sp)

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- The field at a diagonal point. -/
def Zf (T : Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (w : V) : V := ∑ d, σ d • KC T (sp d, d) w

theorem sum_lit {M : Type*} [AddCommGroup M] [Module ℝ M] (σ : Fin 3 → ℝ) (f : Fin 9 × Fin 3 → M) : ∑ e, (Lp σ) e • f e = ∑ d, σ d • f (sp d, d) := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (sp a) (fun i _ h => by change (if i = sp a then σ a else 0) • _ = _; rw [ite_eq_right h, zero_smul]) (fun h => absurd (mem_univ _) h)]
  change (if sp a = sp a then σ a else 0) • _ = _; rw [ite_eq_left rfl]

theorem bt_diag {κ : Type*} [Fintype κ] {T : Idx → V →L[ℂ] V} (hT : Maj T) {U : κ → (Fin 9 × Fin 3) → V →L[ℂ] V} (hU : ∀ d e w, Aop U d e w = (2 : ℂ) • Dv T (F d e) w)
    (σ : Fin 3 → ℝ) (j : Fin 3) (w : V) : Bt U (Lp σ) (sp j, j) w = (-1 / 2 : ℝ) • (Zf T σ (KC T (sp j, j) w) - KC T (sp j, j) (Zf T σ w)) := by
  have q (d) : (Lp σ) d • Bpq (lin T) d (sp j, j) w = ((Lp σ) d : ℂ) • Aop U d (sp j, j) w - (if d = (sp j, j) then ((16 * (Lp σ) (sp j, j) : ℝ) : ℂ) • w else 0) := by
    unfold Bpq; rw [LinearMap.sub_apply, LinearMap.smul_apply, D_lin, hU, LinearMap.smul_apply, ← Complex.coe_smul ((Lp σ) d), smul_sub]
    refine congrArg₂ _ rfl ?_
    split_ifs with hd
    · subst hd; rw [Module.End.one_apply, smul_smul]; congr 1; push_cast; ring
    · rw [zero_smul, smul_zero]
  have b : Bt U (Lp σ) (sp j, j) w = ∑ d, (Lp σ) d • Bpq (lin T) d (sp j, j) w := by
    unfold Bt; rw [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply]
    simp only [q, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, _root_.smul_apply]; rfl
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  have e0 : ∀ a c : Fin 3, eps a a c = 0 := by decide
  have p (d : Fin 3) : Bpq (lin T) (sp d, d) (sp j, j) w = (-1 / 2 : ℝ) • (KC T (sp d, d) (KC T (sp j, j) w) - KC T (sp j, j) (KC T (sp d, d) w)) := by
    have z : ((if (sp d, d).2 = (sp j, j).2 then FCP.CasimirAlgebra.S (lin T) (sp d, d).1 (sp j, j).1 else 0) + (if (sp d, d).1 = (sp j, j).1 then ∑ c, (eps (sp d, d).2 (sp j, j).2 c : ℂ) • C (lin T) c else 0) : Module.End ℂ V) = 0 := by
      dsimp only
      by_cases h : d = j
      · subst h; simp [FCP.CasimirAlgebra.S, e0]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (inj d j h'), add_zero]
    unfold Bpq
    have hw := ward (car_lin hT.car) (sp d, d) (sp j, j)
    rw [hw, z, smul_zero, add_zero, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    simp only [KC_apply]
    rw [← Complex.coe_smul (-1 / 2 : ℝ)]; congr 1; push_cast; ring
  rw [b, sum_lit σ fun d => Bpq (lin T) d (sp j, j) w]
  simp only [p]
  unfold Zf
  rw [map_sum, ← sum_sub_distrib, smul_sum]
  exact sum_congr rfl fun d _ => by rw [KC_real, ← smul_sub, smul_comm]

/-- `[Z(σ), K_j]`. -/
def Wf (T : Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (j : Fin 3) (w : V) : V := Zf T σ (KC T (sp j, j) w) - KC T (sp j, j) (Zf T σ w)
theorem tB_diag {κ : Type*} [Fintype κ] {T : Idx → V →L[ℂ] V} (hT : Maj T) {U : κ → (Fin 9 × Fin 3) → V →L[ℂ] V} (hU : ∀ d e w, Aop U d e w = (2 : ℂ) • Dv T (F d e) w)
    (p w : V) (σ : Fin 3 → ℝ) (j : Fin 3) : tB U p w (Lp σ) (sp j, j) = (-1 / 2) * rp p (Wf T σ j w) := by
  unfold tB; rw [bt_diag hT hU, rp_smul_right]; rfl
theorem Zf_sum (T : Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) {ι : Type*} (s : Finset ι) (r : ι → ℝ) (f : ι → V) : Zf T σ (∑ i ∈ s, r i • f i) = ∑ i ∈ s, r i • Zf T σ (f i) := by
  unfold Zf; simp only [map_sum, KC_real, smul_sum]; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun d _ => smul_comm _ _ _
/-- The trace of the commutator field is zero. -/
theorem Wf_trace (T : Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (w : V) : ∑ j, σ j • Wf T σ j w = 0 := by
  unfold Wf; simp only [smul_sub, sum_sub_distrib]
  rw [← Zf_sum T σ univ σ fun j => KC T (sp j, j) w]
  exact sub_self _

theorem Zf_mon (T : Idx → V →L[ℂ] V) {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V n) : (fun σ => Zf T σ (f σ)) ∈ VMon V (n + 1) := by
  have : (fun σ => Zf T σ (f σ)) = (fun σ => σ 0 • KC T (sp 0, 0) (f σ)) + (fun σ => σ 1 • KC T (sp 1, 1) (f σ)) + fun σ => σ 2 • KC T (sp 2, 2) (f σ) := by
    funext σ; unfold Zf; rw [Fin.sum_univ_three]; rfl
  rw [this]
  exact (VMon V (n + 1)).add_mem ((VMon V (n + 1)).add_mem (vmon_step _ 0 hf) (vmon_step _ 1 hf)) (vmon_step _ 2 hf)
theorem clm_mon (A : V →L[ℂ] V) {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V n) : (fun σ => A (f σ)) ∈ VMon V n := by
  induction hf using Submodule.span_induction with
  | zero => convert (VMon V n).zero_mem using 1; funext σ; exact map_zero A
  | add a b _ _ ha hb => convert (VMon V n).add_mem ha hb using 1; funext σ; exact map_add A _ _
  | smul r a _ ha => convert (VMon V n).smul_mem r ha using 1; funext σ; exact clm_real A r _
  | mem a ha => obtain ⟨t, w, ht, rfl⟩ := ha; exact Submodule.subset_span ⟨t, A w, ht, funext fun σ => clm_real A _ _⟩
theorem tdot_mon (T : Idx → V →L[ℂ] V) {m n : ℕ} {p w : (Fin 3 → ℝ) → V} (hp : p ∈ VMon V m) (hw : w ∈ VMon V n) :
    (fun σ => σ 0 * ((-1 / 2) * rp (p σ) (Wf T σ 0 (w σ)))) ∈ Mon (m + (n + 1 + 1)) := by
  have h : (fun σ => Wf T σ 0 (w σ)) ∈ VMon V (n + 1) := (VMon V (n + 1)).sub_mem (Zf_mon T (clm_mon (KC T (sp 0, 0)) hw)) (clm_mon (KC T (sp 0, 0)) (Zf_mon T hw))
  have t := (Mon (m + (n + 1 + 1))).smul_mem (-1 / 2 : ℝ) (rp_mon hp (vmon_step (ContinuousLinearMap.id ℂ V) 0 h))
  refine (congrArg (· ∈ Mon (m + (n + 1 + 1))) (funext fun σ => ?_)).mp t
  change (-1 / 2 : ℝ) * rp (p σ) (σ 0 • Wf T σ 0 (w σ)) = _
  rw [rp_smul_right]; ring
theorem tdot_trace (T : Idx → V →L[ℂ] V) (p w : V) (σ : Fin 3 → ℝ) : ∑ j, σ j * ((-1 / 2) * rp p (Wf T σ j w)) = 0 := by
  have e := congrArg (rp p) (Wf_trace T σ w)
  rw [rp_sum_r] at e
  simp only [rp_smul_right] at e
  have z : rp p 0 = 0 := by unfold rp; rw [inner_zero_right]; rfl
  rw [z] at e
  calc _ = (-1 / 2) * ∑ j, σ j * rp p (Wf T σ j w) := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [e, mul_zero]
end Generic

/-! ### Cores -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

abbrev Co2 := Family × ℕ
def crC (a : Co2) : Boson 2 → Fermion 2 := originalTrialCore MP s₀ a.1 a.2
def dgr (a : Co2) : ℕ := a.2 + a.1.degree
theorem cr_growth (a : Co2) : (crC a).HasTemperateGrowth := core_tg MP s₀ a.1 a.2
theorem cr_cont (a : Co2) : Continuous (crC a) := (cr_growth a).1.continuous

theorem lit_one (i : Fin 9) (a : Fin 3) : (fun σ : Fin 3 → ℝ => lit σ (i, a)) ∈ OMon ℝ 1 := by
  by_cases h : i = sp a
  · refine Submodule.subset_span ?_
    fin_cases a
    · exact ⟨(1, 0, 0), 1, rfl, funext fun σ => by simp [lit, mn, h]⟩
    · exact ⟨(0, 1, 0), 1, rfl, funext fun σ => by simp [lit, mn, h]⟩
    · exact ⟨(0, 0, 1), 1, rfl, funext fun σ => by simp [lit, mn, h]⟩
  · have e : (fun σ : Fin 3 → ℝ => lit σ (i, a)) = 0 := funext fun σ => ite_eq_right h
    rw [e]; exact (OMon ℝ 1).zero_mem
theorem cr_mon (a : Co2) : (fun σ => crC a (Lp σ)) ∈ VMon (Fermion 2) (dgr a) :=
  vmon_of (family_mon (x := fun σ i a => lit σ (i, a)) lit_one (fun a i => (originalTrialK MP a i).restrictScalars ℝ) a.1 a.2) s₀

/-- The derivative along the first direction. -/
theorem dcr_mon (a : Co2) {n : ℕ} (h : dgr a = n + 1) : (fun σ => dP (crC a) (sp 0, (0 : Fin 3)) (Lp σ)) ∈ VMon (Fermion 2) n := by
  have m := cr_mon a; rw [h] at m
  obtain ⟨g, h1, h2⟩ := line_mon m
  have : (fun σ => dP (crC a) (sp 0, (0 : Fin 3)) (Lp σ)) = g := funext fun σ => (line (cr_growth a) σ 0).unique (h2 σ)
  rw [this]; exact h1

theorem cof_lit' (g : Pt → Pt) (σ : Fin 3 → ℝ) (j : Fin 3) : cof g (lit σ) j j = σ j * g (lit σ) (sp j, j) := by
  have s : ∑ i, lit σ (i, j) * g (lit σ) (i, j) = σ j * g (lit σ) (sp j, j) := by
    rw [sum_eq_single (sp j) (fun i _ hi => by unfold lit; dsimp only; rw [ite_eq_right hi, zero_mul]) (fun hi => absurd (mem_univ _) hi)]
    unfold lit; dsimp only; rw [ite_eq_left rfl]
  unfold cof; rw [s]; ring

/-- The two fields of a pair of cores, minus a list. -/
def nuM (a b : Co2) (R : List MRow) (x : Pt) (j k : Fin 3) : ℝ := cof (gn (crC a) (crC b)) x j k - mat R x j k
def tM (a b : Co2) (R : List MRow) (x : Pt) (j k : Fin 3) : ℝ := cof (gt (crC a) (crC b)) x j k - mat R x j k
theorem nuM_MF (a b : Co2) (R) : MF (nuM a b R) :=
  (cof_MF (gn_Co (cr_cont a) (cr_growth b) (core_cov a.1 a.2) (core_cov b.1 b.2) (FCP.ConsumerNT.core_GC a.1 a.2) (FCP.ConsumerNT.core_GC b.1 b.2))).sub (mat_MF R)
theorem tM_MF (a b : Co2) (R) : MF (tM a b R) :=
  (cof_MF (gt_Co (cr_cont a) (cr_cont b) (core_cov a.1 a.2) (core_cov b.1 b.2) (FCP.ConsumerNT.core_GC a.1 a.2) (FCP.ConsumerNT.core_GC b.1 b.2))).sub (mat_MF R)

theorem gn_at (P Q : Boson 2 → Fermion 2) (σ : Fin 3 → ℝ) (e) : gn P Q (lit σ) e = rp (P (Lp σ)) (dP Q e (Lp σ)) := rfl
theorem gt_diag (P Q : Boson 2 → Fermion 2) (σ : Fin 3 → ℝ) (j : Fin 3) :
    gt P Q (lit σ) (sp j, j) = (-1 / 2) * rp (P (Lp σ)) (Wf th σ j (Q (Lp σ))) :=
  (show gt P Q (lit σ) (sp j, j) = tB Tnn (P (Lp σ)) (Q (Lp σ)) (Lp σ) (sp j, j) from rfl).trans (tB_diag maj₀ FCP.LowRecords.A_literal _ _ σ j)

/-! ### Lists of the right weight -/
def okR (m : ℕ) (R : List MRow) : Bool := R.all fun r => decide (r.1.1 + 2 * r.1.2.1 + 3 * r.1.2.2 + r.2.1 = m ∧ (1 ≤ r.2.1 ∨ 1 ≤ r.1.2.2) ∧ r.2.1 ≤ 2)
theorem sq_mon (j : Fin 3) : (fun σ : Fin 3 → ℝ => σ j ^ 2) ∈ OMon ℝ 2 := by
  refine Submodule.subset_span ?_
  fin_cases j
  · exact ⟨(2, 0, 0), 1, rfl, funext fun σ => by simp [mn]⟩
  · exact ⟨(0, 2, 0), 1, rfl, funext fun σ => by simp [mn]⟩
  · exact ⟨(0, 0, 2), 1, rfl, funext fun σ => by simp [mn]⟩
theorem sm_mon (e : Ix) : (fun σ => sm e (lit σ)) ∈ OMon ℝ (2 * e.1 + 4 * e.2.1 + 6 * e.2.2) := by
  simp only [sm_lit]
  have a := sq_mon 0; have b := sq_mon 1; have c := sq_mon 2
  exact omon_mul (omon_mul (omon_pow (omon_add (omon_add a b) c) e.1) (omon_pow (omon_add (omon_add (omon_mul (m := 2) (n := 2) a b) (omon_mul (m := 2) (n := 2) a c)) (omon_mul (m := 2) (n := 2) b c)) e.2.1))
    (omon_pow (omon_mul (m := 4) (n := 2) (omon_mul (m := 2) (n := 2) a b) c) e.2.2)
theorem val_mon {m : ℕ} : ∀ {R : List MRow}, okR m R = true → LineRule.val R ∈ Mon (2 * m)
  | [], _ => (Mon (2 * m)).zero_mem
  | r :: R, h => by
    have h' : (decide _ && okR m R) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨hw, -⟩ := of_decide_eq_true h'.1
    have t : (fun σ => sm r.1 (lit σ) * (σ 0 ^ 2) ^ r.2.1) ∈ Mon (2 * m) := by
      have := omon_mul (sm_mon r.1) (omon_pow (sq_mon 0) r.2.1)
      rw [show 2 * r.1.1 + 4 * r.1.2.1 + 6 * r.1.2.2 + 2 * r.2.1 = 2 * m by omega] at this
      exact mon_iff this
    have e : LineRule.val (r :: R) = (r.2.2 : ℝ) • (fun σ => sm r.1 (lit σ) * (σ 0 ^ 2) ^ r.2.1) + LineRule.val R := by
      funext σ; unfold LineRule.val; rw [List.map_cons, List.sum_cons]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact (Mon (2 * m)).add_mem ((Mon (2 * m)).smul_mem _ t) (val_mon h'.2)
theorem val_zero {m : ℕ} (σ : Fin 3 → ℝ) (h0 : σ 0 = 0) : ∀ {R : List MRow}, okR m R = true → LineRule.val R σ = 0
  | [], _ => rfl
  | r :: R, h => by
    have h' : (decide _ && okR m R) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨-, hz, -⟩ := of_decide_eq_true h'.1
    have e : LineRule.val (r :: R) σ = (r.2.2 : ℝ) * sm r.1 (lit σ) * (σ 0 ^ 2) ^ r.2.1 + LineRule.val R σ := by unfold LineRule.val; rw [List.map_cons, List.sum_cons]
    rw [e, val_zero σ h0 h'.2, sm_lit, h0]
    rcases hz with hz | hz
    · rw [zero_pow (n := 2) (by decide), zero_pow (by omega : r.2.1 ≠ 0)]; ring
    · rw [zero_pow (n := 2) (by decide), zero_mul (σ 1 ^ 2), zero_mul (σ 2 ^ 2), zero_pow (by omega : r.1.2.2 ≠ 0)]; ring

/-- The trace of a list, as a polynomial. -/
def trL (R : List MRow) : Poly := R.flatMap fun r => match r.2.1 with
  | 0 => [(r.1, 3 * r.2.2)]
  | 1 => [((r.1.1 + 1, r.1.2.1, r.1.2.2), r.2.2)]
  | _ => [((r.1.1 + 2, r.1.2.1, r.1.2.2), r.2.2), ((r.1.1, r.1.2.1 + 1, r.1.2.2), -2 * r.2.2)]
theorem trL_eq {m : ℕ} (σ : Fin 3 → ℝ) : ∀ {R : List MRow}, okR m R = true → ∑ j, mat R (lit σ) j j = ev (trL R) (Lp σ)
  | [], _ => by unfold trL mat ev; simp
  | r :: R, h => by
    have h' : (decide _ && okR m R) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨-, -, hp⟩ := of_decide_eq_true h'.1
    have ih := trL_eq (m := m) σ h'.2
    obtain ⟨e, p, q⟩ := r
    have e0 (j) : mat ((e, p, q) :: R) (lit σ) j j = (q : ℝ) * sm e (lit σ) * (σ j ^ 2) ^ p + mat R (lit σ) j j := by rw [mat_lit, mat_lit, List.map_cons, List.sum_cons]
    have e1 : trL ((e, p, q) :: R) = trL [(e, p, q)] ++ trL R := by unfold trL; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e1, ev_append, ← ih]; simp only [e0, sum_add_distrib]; congr 1
    rw [Fin.sum_univ_three, ev_lit]
    dsimp only at hp
    interval_cases p <;> (unfold trL; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sm_lit, pow_add, pow_zero, pow_one]; push_cast; ring)

/-! ### Reduction to integer points -/
theorem nm_shape {M : Pt → M3} (H : MF M) {m : ℕ} (h : (fun σ => M (lit σ) 0 0) ∈ Mon (2 * m)) (z : ∀ σ : Fin 3 → ℝ, σ 0 = 0 → M (lit σ) 0 0 = 0) : Sh m fun σ => M (lit σ) 0 0 where
  mon := h
  sg a b c := by
    refine ⟨lit_signs (H.row 0 0) fun i => ?_, lit_signs (H.row 0 0) fun i => ?_, lit_signs (H.row 0 0) fun i => ?_⟩ <;> fin_cases i <;> simp
  sw a b c := by
    have s := H.swap ![a, b, c] (b := 1) (c := 2) (by decide) 0
    have e : ex 1 2 ![a, b, c] = ![a, c, b] := by funext i; fin_cases i <;> simp [ex, Equiv.swap_apply_def]
    rw [e] at s; exact s
  zr b c := z _ rfl
theorem ex01 (a b c : ℝ) : ex 0 1 ![a, b, c] = ![b, a, c] := by funext i; fin_cases i <;> simp [ex, Equiv.swap_apply_def]
theorem ex02 (a b c : ℝ) : ex 0 2 ![a, b, c] = ![c, b, a] := by funext i; fin_cases i <;> simp [ex, Equiv.swap_apply_def]
theorem swap_sum {M : Pt → M3} (H : MF M) (a b c : ℝ) : M (lit ![a, b, c]) 0 0 + M (lit ![b, a, c]) 0 0 + M (lit ![c, b, a]) 0 0 = ∑ j, M (lit ![a, b, c]) j j := by
  have s1 := H.swap ![a, b, c] (b := 0) (c := 1) (by decide) 0
  have s2 := H.swap ![a, b, c] (b := 0) (c := 2) (by decide) 0
  rw [ex01] at s1; rw [ex02] at s2
  rw [s1, s2, Fin.sum_univ_three]; rfl

/-- The entry `j` at `X` is the first entry at the exchanged point. -/
def xc (X : P3) : Fin 3 → P3 | 0 => X | 1 => (X.2.1, X.1, X.2.2) | 2 => (X.2.2, X.2.1, X.1)
theorem xc_val {M : Pt → M3} (H : MF M) (X : P3) (j : Fin 3) : M (lit (rv (xc X j))) 0 0 = M (lit (rv X)) j j := by
  fin_cases j
  · rfl
  · have s := H.swap (rv X) (b := 0) (c := 1) (by decide) 0
    unfold rv at s ⊢; rw [ex01] at s; exact s
  · have s := H.swap (rv X) (b := 0) (c := 2) (by decide) 0
    unfold rv at s ⊢; rw [ex02] at s; exact s

/-- Agreement at a point. -/
theorem field_zero {M : Pt → M3} (H : MF M) {m : ℕ} (h : (fun σ => M (lit σ) 0 0) ∈ Mon (2 * m)) (z : ∀ σ : Fin 3 → ℝ, σ 0 = 0 → M (lit σ) 0 0 = 0)
    (t : ∀ σ : Fin 3 → ℝ, ∑ j, M (lit σ) j j = 0) {Z : List (P3 × Fin 3)} {Y : List P3} {W : List (List ℚ)} (k : tabM m (Z.map fun p => xc p.1 p.2) Y W = true)
    (hz : ∀ p ∈ Z, M (lit (rv p.1)) p.2 p.2 = 0) (x : Pt) (j l : Fin 3) : M x j l = 0 :=
  H.zero (fun σ => (nm_shape H h z).uniq k (fun X hX => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hX
    rw [xc_val H]; exact hz p hp) (fun a b c => by rw [swap_sum H]; exact t _) σ) x j l

theorem euler_lit {P : Boson 2 → Fermion 2} (hP : P.HasTemperateGrowth) {n : ℕ} (hh : ∀ (t : ℝ) x, P (t • x) = t ^ n • P x) (σ : Fin 3 → ℝ) : ∑ j, σ j • dP P (sp j, j) (Lp σ) = (n : ℝ) • P (Lp σ) := by
  exact (sum_lit σ fun e => dP P e (Lp σ)).symm.trans (euler hP hh (Lp σ))
theorem cr_hom (a : Co2) (t : ℝ) (x : Boson 2) : crC a (t • x) = t ^ dgr a • crC a x := by
  unfold crC dgr; rw [originalTrialCore_smul, Nat.add_comm]

/-- **`ν` of two cores.** -/
theorem nu_reduce {a b : Co2} {m : ℕ} {R : List MRow} {L : Poly} (hd : dgr a + dgr b = 2 * m) (h1 : 1 ≤ dgr b) (ok : okR m R = true)
    (hm : ∀ x, rp (crC a x) (crC b x) = ev L x) (ht : ∀ x, ev (trL R) x = (dgr b : ℝ) * ev L x)
    {Z : List (P3 × Fin 3)} {Y : List P3} {W : List (List ℚ)} (k : tabM m (Z.map fun p => xc p.1 p.2) Y W = true)
    (hz : ∀ p ∈ Z, rv p.1 p.2 * rp (crC a (Lp (rv p.1))) (dP (crC b) (sp p.2, p.2) (Lp (rv p.1))) = mat R (lit (rv p.1)) p.2 p.2) (x : Pt) (j l : Fin 3) :
    cof (gn (crC a) (crC b)) x j l = mat R x j l := by
  refine sub_eq_zero.mp (field_zero (nuM_MF a b R) (m := m) ?_ ?_ ?_ k (fun p hp => ?_) x j l)
  · have e : (fun σ => nuM a b R (lit σ) 0 0) = (fun σ => σ 0 * rp (crC a (Lp σ)) (dP (crC b) (sp 0, (0 : Fin 3)) (Lp σ))) - LineRule.val R := by
      funext σ; unfold nuM; rw [cof_lit', val_mat]; rfl
    rw [e]
    obtain ⟨n, hn⟩ : ∃ n, dgr b = n + 1 := ⟨dgr b - 1, by omega⟩
    refine (Mon (2 * m)).sub_mem ?_ (val_mon ok)
    have t := rp_mon (cr_mon a) (vmon_step (ContinuousLinearMap.id ℂ _) 0 (dcr_mon b hn))
    rw [show dgr a + (n + 1) = 2 * m by omega] at t
    refine (congrArg (· ∈ Mon (2 * m)) (funext fun σ => ?_)).mp t
    exact rp_smul_right _ _ _
  · intro σ h0; unfold nuM; rw [cof_lit', val_mat, h0, zero_mul, val_zero σ h0 ok, sub_zero]
  · intro σ; unfold nuM; rw [sum_sub_distrib, trL_eq σ ok, ht]
    simp only [cof_lit', gn_at]
    have e := congrArg (rp (crC a (Lp σ))) (euler_lit (cr_growth b) (cr_hom b) σ)
    rw [rp_smul_right, rp_sum_r] at e
    simp only [rp_smul_right] at e
    rw [e, hm]; exact sub_self _
  · unfold nuM; rw [cof_lit', gn_at, hz p hp, sub_self]

/-- **`t` of two cores.** -/
theorem t_reduce {a b : Co2} {m : ℕ} {R : List MRow} (hd : dgr a + dgr b + 2 = 2 * m) (ok : okR m R = true) (ht : ∀ x, ev (trL R) x = 0)
    {Z : List (P3 × Fin 3)} {Y : List P3} {W : List (List ℚ)} (k : tabM m (Z.map fun p => xc p.1 p.2) Y W = true)
    (hz : ∀ p ∈ Z, rv p.1 p.2 * ((-1 / 2) * rp (crC a (Lp (rv p.1))) (Wf th (rv p.1) p.2 (crC b (Lp (rv p.1))))) = mat R (lit (rv p.1)) p.2 p.2) (x : Pt) (j l : Fin 3) :
    cof (gt (crC a) (crC b)) x j l = mat R x j l := by
  refine sub_eq_zero.mp (field_zero (tM_MF a b R) (m := m) ?_ ?_ ?_ k (fun p hp => ?_) x j l)
  · have e : (fun σ => tM a b R (lit σ) 0 0) = (fun σ => σ 0 * ((-1 / 2) * rp (crC a (Lp σ)) (Wf th σ 0 (crC b (Lp σ))))) - LineRule.val R := by
      funext σ; unfold tM; rw [cof_lit', val_mat, gt_diag]; rfl
    rw [e]
    have t := tdot_mon th (cr_mon a) (cr_mon b)
    rw [show dgr a + (dgr b + 1 + 1) = 2 * m by omega] at t
    exact (Mon (2 * m)).sub_mem t (val_mon ok)
  · intro σ h0; unfold tM; rw [cof_lit', val_mat, h0, zero_mul, val_zero σ h0 ok, sub_zero]
  · intro σ; unfold tM; rw [sum_sub_distrib, trL_eq σ ok, ht, sub_zero]
    simp only [cof_lit', gt_diag]
    exact tdot_trace th _ _ σ
  · unfold tM; rw [cof_lit', gt_diag, hz p hp, sub_self]

#print axioms t_reduce
#print axioms bt_diag
#print axioms nu_reduce
end
end FCP.WardDiag
