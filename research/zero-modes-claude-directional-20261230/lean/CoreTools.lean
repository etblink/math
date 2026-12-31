import DirTables
import PotNum

/-! LOCAL CANDIDATE, not qualified. From integer pairings to the core tables.

`cq`: the rational product of the core constants. `nu_pt`, `phi_pt`, `t_pt`, `v_pt`: one evaluation, checked by a Boolean on rationals.
**`nu_pair`**, **`t_pair`**, **`v_pair`**: a table entry is correct when the evaluations of its weight agree and its trace is right.
**`nC_rev`**, **`nC_self`** (product rule), **`tC_rev`** (exchange): the remaining ordered pairs. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.DirTables
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.MatField FCP.LineRule FCP.WardDiag FCP.PairCov
open FCP.PureRecords FCP.MixedRecords FCP.HigherMoments FCP.InvariantPowers FCP.SeedMoments FCP.PotOp FCP.CoreShape FCP.QuarticForm FCP.DiagonalForm FCP.SectionParity
open FCP.BlockArrays (rX cN κF ca dz wz tD va kL opT nu_num t_num k_num fam_shift)
open FCP.TriangleGauge (sp)

/-! ### Constants -/
def k0 : Family → ℚ | .S => 1 | .Phi => 4 | .H3 => -208 / 55
def d0 : Family → ℕ | .S => 0 | _ => 1
/-- Equal parity. -/
def cq (a b : Co2) : ℚ := 2 ^ ((a.2 + d0 a.1 + (b.2 + d0 b.1)) / 2) * (k0 a.1 * k0 b.1)
/-- Opposite parity, times `√2`. -/
def cq2 (a b : Co2) : ℚ := 2 ^ ((a.2 + d0 a.1 + (b.2 + d0 b.1) + 1) / 2) * (k0 a.1 * k0 b.1)
def evn (a b : Co2) : Bool := decide ((a.2 + d0 a.1 + (b.2 + d0 b.1)) % 2 = 0)
theorem r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem r2p (n : ℕ) : Real.sqrt 2 ^ (2 * n) = 2 ^ n := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
theorem kF (f : Family) : κF f = k0 f * Real.sqrt 2 ^ d0 f := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have r := r2
  cases f
  · simp [κF, k0, d0]
  · simp only [κF, k0, d0, pow_one]; rw [div_eq_iff h, mul_assoc, r]; norm_num
  · simp only [κF, k0, d0, pow_one]; push_cast
    rw [neg_eq_iff_eq_neg, div_eq_iff (by positivity)]; linear_combination (-208 : ℝ) * r
theorem cN_prod (a b : Co2) : cN a * cN b = k0 a.1 * k0 b.1 * Real.sqrt 2 ^ (a.2 + d0 a.1 + (b.2 + d0 b.1)) := by
  unfold cN; rw [kF, kF]; simp only [pow_add]; ring
theorem cN_even {a b : Co2} (h : evn a b = true) : cN a * cN b = cq a b := by
  have h := of_decide_eq_true h
  rw [cN_prod]; unfold cq
  generalize a.2 + d0 a.1 + (b.2 + d0 b.1) = n at *
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [r2p, Nat.mul_div_cancel_left _ (by decide)]; push_cast; ring
theorem cN_odd {a b : Co2} (h : evn a b = false) : cN a * cN b * 2 = Real.sqrt 2 * cq2 a b := by
  have h := of_decide_eq_false h
  rw [cN_prod]; unfold cq2
  generalize a.2 + d0 a.1 + (b.2 + d0 b.1) = n at *
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ, r2p]; push_cast; rw [pow_succ]; ring

/-! ### Evaluations -/
/-- The `(j, j)` entry of a list at an integer point. -/
def cmp (X : P3) : Fin 3 → ℤ | 0 => X.1 | 1 => X.2.1 | 2 => X.2.2
def mtq (R : List MRow) (X : P3) (j : Fin 3) : ℚ := (R.map fun r => r.2.2 * (emq r.1 X : ℚ) * ((cmp X j : ℚ) ^ 2) ^ r.2.1).sum
theorem rv_cmp (X : P3) (j : Fin 3) : rv X j = (cmp X j : ℝ) := by fin_cases j <;> rfl
theorem sm_emq (e : Ix) (X : P3) : sm e (lit (rv X)) = (emq e X : ℝ) := by rw [sm_lit]; unfold emq rv; push_cast; simp
theorem mtq_eq (R : List MRow) (X : P3) (j : Fin 3) : mat R (lit (rv X)) j j = (mtq R X j : ℝ) := by
  rw [mat_lit]; unfold mtq; rw [Rat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  dsimp only [Function.comp_apply]; rw [sm_emq, rv_cmp]; push_cast; ring
def evq (L : Poly) (X : P3) : ℚ := (L.map fun r => r.2 * (emq r.1 X : ℚ)).sum
theorem evq_eq (L : Poly) (X : P3) : evp L (lit (rv X)) = (evq L X : ℝ) := by
  unfold evp evq; rw [Rat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  dsimp only [Function.comp_apply]; rw [sm_emq]; push_cast; ring
theorem rv_rX (x y z : ℤ) : rv (x, y, z) = rX ![x, y, z] := by funext i; fin_cases i <;> rfl

def nuOk (a b : Co2) (X : P3) (j : Fin 3) (T : ℤ) : Bool := evn a b && decide (cmp X j * (cq a b * T) / 8072064 = mtq (nuT a b) X j)
theorem nu_pt {a b : Co2} {x y z T : ℤ} {j : Fin 3} (hb : b.1 ≠ .Phi) (h : tD (ca a ![x, y, z]) (dz b.1 ![x, y, z] j b.2) = T) (c : nuOk a b (x, y, z) j T = true) :
    rv (x, y, z) j * rp (crC a (Lp (rv (x, y, z)))) (dP (crC b) (sp j, j) (Lp (rv (x, y, z)))) = mat (nuT a b) (lit (rv (x, y, z))) j j := by
  unfold nuOk at c; rw [Bool.and_eq_true] at c
  rw [mtq_eq, ← of_decide_eq_true c.2, rv_cmp, rv_rX, nu_num hb, h, cN_even c.1]; push_cast; ring
def tOk (a b : Co2) (X : P3) (j : Fin 3) (T : ℤ) : Bool := evn a b && decide (cmp X j * (-2 * cq a b * T) / 8072064 = mtq (tT a b) X j)
theorem t_pt {a b : Co2} {x y z T : ℤ} {j : Fin 3} (h : tD (ca a ![x, y, z]) (wz b ![x, y, z] j) = T) (c : tOk a b (x, y, z) j T = true) :
    rv (x, y, z) j * ((-1 / 2) * rp (crC a (Lp (rv (x, y, z)))) (Wf th (rv (x, y, z)) j (crC b (Lp (rv (x, y, z)))))) = mat (tT a b) (lit (rv (x, y, z))) j j := by
  unfold tOk at c; rw [Bool.and_eq_true] at c
  rw [mtq_eq, ← of_decide_eq_true c.2, rv_cmp, rv_rX, t_num, h, cN_even c.1]; push_cast; ring
def vOk (a b : Co2) (X : P3) (m T : ℤ) : Bool := !evn a b && decide (cq2 a b * m * T / 8072064 = evq (vT a b) X)
theorem v_pt {a b : Co2} {x y z o m l0 l1 l2 T : ℤ} (ho : x * y * z = m * o) (h0 : x * (y ^ 2 + z ^ 2) = m * l0) (h1 : y * (x ^ 2 + z ^ 2) = m * l1) (h2 : z * (x ^ 2 + y ^ 2) = m * l2)
    (h : tD (ca a ![x, y, z]) (va o [(l0, 0, 0), (l1, 1, 1), (l2, 2, 2)] b ![x, y, z]) = T) (c : vOk a b (x, y, z) m T = true) :
    vf a b (lit (rv (x, y, z))) = Real.sqrt 2 * evp (vT a b) (lit (rv (x, y, z))) := by
  unfold vOk at c; rw [Bool.and_eq_true, Bool.not_eq_true'] at c
  have k := v_num a b ![x, y, z] (o := o) (m := m) (l := ![l0, l1, l2]) ho (by
    intro j; fin_cases j
    · refine Eq.trans ?_ h0; change x * (x ^ 2 + y ^ 2 + z ^ 2 - x ^ 2) = _; ring
    · refine Eq.trans ?_ h1; change y * (x ^ 2 + y ^ 2 + z ^ 2 - y ^ 2) = _; ring
    · refine Eq.trans ?_ h2; change z * (x ^ 2 + y ^ 2 + z ^ 2 - z ^ 2) = _; ring)
  have h' : tD (ca a ![x, y, z]) (va o [(![l0, l1, l2] 0, 0, 0), (![l0, l1, l2] 1, 1, 1), (![l0, l1, l2] 2, 2, 2)] b ![x, y, z]) = T := h
  rw [evq_eq, ← of_decide_eq_true c.2, rv_rX, k, h']
  push_cast; linear_combination ((m : ℝ) * T / 8072064) * cN_odd c.1

/-- The operator vanishes at rank one. -/
theorem Cd_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (Th : FCP.ColourSpin.Idx → V →L[ℂ] V) (a w : V) : rp a (Cd Th (rv (1, 0, 0)) w) = 0 := by
  have r0 : rv (1, 0, 0) 0 = 1 := by simp [rv]
  have r1 : rv (1, 0, 0) 1 = 0 := by simp [rv]
  have r2 : rv (1, 0, 0) 2 = 0 := by simp [rv]
  have z : Cd Th (rv (1, 0, 0)) w = 0 := by unfold Cd; rw [Fin.sum_univ_three, r0, r1, r2]; simp
  rw [z]; unfold rp; simp
theorem v_one {a b : Co2} (c : decide (evq (vT a b) (1, 0, 0) = 0) = true) : vf a b (lit (rv (1, 0, 0))) = Real.sqrt 2 * evp (vT a b) (lit (rv (1, 0, 0))) := by
  rw [evq_eq, of_decide_eq_true c, vf_diag, Cd_one, Rat.cast_zero, mul_zero]

/-! ### Derivatives of the mass polynomials, every direction -/
theorem ex_sm (e : Ix) (j : Fin 3) (σ : Fin 3 → ℝ) : sm e (lit (ex 0 j σ)) = sm e (lit σ) := by
  rw [sm_lit, sm_lit]; fin_cases j <;> simp [ex, Equiv.swap_apply_def] <;> ring
theorem ex_ev (L : Poly) (j : Fin 3) (σ : Fin 3 → ℝ) : ev L (Lp (ex 0 j σ)) = ev L (Lp σ) := by
  rw [ev_lit, ev_lit]; exact congrArg List.sum (List.map_congr_left fun r _ => by rw [ex_sm])
theorem ex_upd (j : Fin 3) (σ : Fin 3 → ℝ) (z : ℝ) : Function.update σ j z = ex 0 j (Function.update (ex 0 j σ) 0 z) := by
  funext a; fin_cases j <;> fin_cases a <;> simp [ex, Equiv.swap_apply_def, Function.update]
theorem ev_dir (L : Poly) (σ : Fin 3 → ℝ) (j : Fin 3) : ∃ d, HasDerivAt (fun z => ev L (Lp (Function.update σ j z))) d (σ j) ∧ σ j * d = mat (Dp L) (lit σ) j j := by
  obtain ⟨d, h1, h2⟩ := ev_deriv L (ex 0 j σ)
  have e : (ex 0 j σ) 0 = σ j := by fin_cases j <;> simp [ex, Equiv.swap_apply_def]
  rw [e] at h1 h2
  refine ⟨d, ?_, ?_⟩
  · have : (fun z => ev L (Lp (Function.update σ j z))) = fun z => ev L (Lp (Function.update (ex 0 j σ) 0 z)) := funext fun z => by rw [ex_upd, ex_ev]
    rw [this]; exact h1
  · rw [h2, ← val_mat]
    by_cases hj : j = 0
    · subst hj; have : ex 0 0 σ = σ := by funext a; simp [ex]
      rw [this]
    · have s := (mat_MF (Dp L)).swap σ (b := 0) (c := j) (Ne.symm hj) 0
      rw [s]; simp

/-- The masses of the cores. -/
theorem md_eval {a b : Co2} (h : okF a.1 b.1 (a.2 + b.2) = true) (x : Boson 2) : rp (crC a x) (crC b x) = ev (md a b) x := mdF_eval h x
/-- Product rule in one direction. -/
theorem md_swap {a b : Co2} (h : okF a.1 b.1 (a.2 + b.2) = true) (σ : Fin 3 → ℝ) (j : Fin 3) :
    σ j * rp (crC a (Lp σ)) (dP (crC b) (sp j, j) (Lp σ)) + σ j * rp (crC b (Lp σ)) (dP (crC a) (sp j, j) (Lp σ)) = mat (Dp (md a b)) (lit σ) j j := by
  obtain ⟨d, h1, h2⟩ := ev_dir (md a b) σ j
  rw [← h2, ← nu_swap (cr_growth a) (cr_growth b) σ j (fun σ => md_eval h (Lp σ)) h1]; ring

/-- The pair `Φ_4, Φ_2`. -/
def phOk (X : P3) (j : Fin 3) (T : ℤ) : Bool := decide (1 / 2 * mtq (Dp (md (.Phi, 3) (.Phi, 3))) X j - cmp X j * 256 * T / 8072064 = mtq (nuT (.Phi, 4) (.Phi, 2)) X j)
theorem phi_pt {x y z T : ℤ} {j : Fin 3} (h : tD (ca (.Phi, 3) ![x, y, z]) (fun k => opT (kL j) k (ca (.Phi, 2) ![x, y, z] k)) = T) (c : phOk (x, y, z) j T = true) :
    rv (x, y, z) j * rp (crC (.Phi, 4) (Lp (rv (x, y, z)))) (dP (crC (.Phi, 2)) (sp j, j) (Lp (rv (x, y, z)))) = mat (nuT (.Phi, 4) (.Phi, 2)) (lit (rv (x, y, z))) j j := by
  have m := md_swap (a := (.Phi, 3)) (b := (.Phi, 3)) (by decide) (rv (x, y, z)) j
  have e := fam_shift .Phi 3 2 (sp j, j) (Lp (rv (x, y, z)))
  have k : (1 / Real.sqrt 2) * rp (crC (.Phi, 3) (Lp (rv (x, y, z)))) (KC th (sp j, j) (crC (.Phi, 2) (Lp (rv (x, y, z))))) = 256 * T / 8072064 := by
    rw [rv_rX, k_num, h]
    have c2 : cN (.Phi, 3) * cN (.Phi, 2) = 128 * Real.sqrt 2 := by
      rw [cN_prod]; simp only [k0, d0]; rw [show 3 + 1 + (2 + 1) = 2 * 3 + 1 by rfl, pow_succ, r2p]; push_cast; ring
    rw [c2]; have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e, k, mul_sub, mtq_eq, ← of_decide_eq_true c]
  have r := rv_cmp (x, y, z) j
  rw [mtq_eq] at m
  push_cast; linear_combination (1 / 2 : ℝ) * m - 256 * T / 8072064 * r

/-! ### Table entries -/
/-- The value of an ordered pair of cores. -/
def Nv (a b : Co2) (R : List MRow) : Prop := ∀ σ : Fin 3 → ℝ, σ 0 * gn (crC a) (crC b) (lit σ) (sp 0, (0 : Fin 3)) = LineRule.val R σ
def Tv (a b : Co2) (R : List MRow) : Prop := ∀ σ : Fin 3 → ℝ, σ 0 * gt (crC a) (crC b) (lit σ) (sp 0, (0 : Fin 3)) = LineRule.val R σ
def nuChk (a b : Co2) (m : ℕ) : Bool := okR m (nuT a b) && (eqS (mons m) (trL (nuT a b)) (mulM (dgr b : ℕ) 0 0 (md a b)) && (okF a.1 b.1 (a.2 + b.2) && decide (dgr a + dgr b = 2 * m ∧ 1 ≤ dgr b)))
theorem nu_pair {a b : Co2} {m : ℕ} (c : nuChk a b m = true) {Z : List (P3 × Fin 3)} {Y : List P3} {W : List (List ℚ)} (k : tabM m (Z.map fun p => xc p.1 p.2) Y W = true)
    (hz : ∀ p ∈ Z, rv p.1 p.2 * rp (crC a (Lp (rv p.1))) (dP (crC b) (sp p.2, p.2) (Lp (rv p.1))) = mat (nuT a b) (lit (rv p.1)) p.2 p.2) : Nv a b (nuT a b) := fun σ => by
  unfold nuChk at c; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at c
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨d1, d2⟩ := of_decide_eq_true c4
  have r := nu_reduce d1 d2 c1 (md_eval c3) (fun x => by rw [ev_eqS c2, ev_mulM]; push_cast; ring) k hz (lit σ) 0 0
  rw [cof_lit', val_mat] at r; exact r
def tChk (a b : Co2) (m : ℕ) : Bool := okR m (tT a b) && (eqS (mons m) (trL (tT a b)) [] && decide (dgr a + dgr b + 2 = 2 * m))
theorem t_pair {a b : Co2} {m : ℕ} (c : tChk a b m = true) {Z : List (P3 × Fin 3)} {Y : List P3} {W : List (List ℚ)} (k : tabM m (Z.map fun p => xc p.1 p.2) Y W = true)
    (hz : ∀ p ∈ Z, rv p.1 p.2 * ((-1 / 2) * rp (crC a (Lp (rv p.1))) (Wf th (rv p.1) p.2 (crC b (Lp (rv p.1))))) = mat (tT a b) (lit (rv p.1)) p.2 p.2) : Tv a b (tT a b) := fun σ => by
  unfold tChk at c; rw [Bool.and_eq_true, Bool.and_eq_true] at c
  have r := t_reduce (of_decide_eq_true c.2.2) c.1 (fun x => by rw [ev_eqS c.2.1]; rfl) k hz (lit σ) 0 0
  rw [cof_lit', val_mat] at r; exact r
def vChk (a b : Co2) (n : ℕ) : Bool := okL n (vT a b) && decide (dgr a + dgr b + 3 = 2 * n)
theorem v_pair {a b : Co2} {n : ℕ} (c : vChk a b n = true) {Z : List P3} {W : List (List ℚ)} (k : tabS n Z W = true)
    (hz : ∀ X ∈ Z, vf a b (lit (rv X)) = Real.sqrt 2 * evp (vT a b) (lit (rv X))) (x : Pt) : vf a b x = Real.sqrt 2 * evp (vT a b) x := by
  unfold vChk at c; rw [Bool.and_eq_true] at c
  exact v_reduce (of_decide_eq_true c.2) _ c.1 k hz x

/-! ### The other ordered pairs -/
theorem gn_dir (a b : Co2) (σ : Fin 3 → ℝ) : gn (crC a) (crC b) (lit σ) (sp 0, (0 : Fin 3)) = rp (crC a (Lp σ)) (dP (crC b) (sp 0, (0 : Fin 3)) (Lp σ)) := rfl
theorem Nv_rev {a b : Co2} {R : List MRow} (h : okF a.1 b.1 (a.2 + b.2) = true) (n : Nv a b R) : Nv b a (Dp (md a b) ++ sclR (-1) R) := fun σ => by
  have s := md_swap h σ 0
  have e := n σ
  rw [gn_dir] at e ⊢
  rw [e, val_mat] at s
  unfold sclR; rw [val_append, val_scale]; push_cast; linarith
theorem Nv_self {a : Co2} (h : okF a.1 a.1 (a.2 + a.2) = true) : Nv a a (sclR (1 / 2) (Dp (md a a))) := fun σ => by
  have s := md_swap h σ 0
  rw [val_mat] at s
  rw [gn_dir]; unfold sclR; rw [val_scale]; push_cast; linarith
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem KC_rp {T : FCP.ColourSpin.Idx → V →L[ℂ] V} (hT : Maj T) (p : Fin 9 × Fin 3) (a b : V) : rp a (KC T p b) = rp (KC T p a) b := by
  rw [KC_apply, KC_apply]; unfold rp; rw [FCP.GramAction.K_sym (sym_lin hT.adj) p]
theorem Zf_sym {T : FCP.ColourSpin.Idx → V →L[ℂ] V} (hT : Maj T) (σ : Fin 3 → ℝ) (p w : V) : rp p (Zf T σ w) = rp (Zf T σ p) w := by
  unfold Zf; rw [rp_sum_r, rp_sum_l]
  exact sum_congr rfl fun d _ => by rw [rp_smul_right, rp_smul_left, KC_rp hT]
theorem Wf_skew {T : FCP.ColourSpin.Idx → V →L[ℂ] V} (hT : Maj T) (σ : Fin 3 → ℝ) (j : Fin 3) (p w : V) : rp p (Wf T σ j w) = -rp w (Wf T σ j p) := by
  have e (a b : V) : rp a (Wf T σ j b) = rp (Zf T σ a) (KC T (sp j, j) b) - rp (KC T (sp j, j) a) (Zf T σ b) := by
    unfold Wf; rw [sub_eq_add_neg, rp_add_right, rp_neg_right, Zf_sym hT, KC_rp hT _ a]; ring
  rw [e, e, ReducedTrial.rp_comm (Zf T σ p), ReducedTrial.rp_comm (KC T (sp j, j) p)]; ring
end Generic
theorem Tv_rev {a b : Co2} {R : List MRow} (n : Tv a b R) : Tv b a (sclR (-1) R) := fun σ => by
  have e := n σ
  rw [gt_diag, Wf_skew maj₀] at e
  rw [gt_diag]; unfold sclR; rw [val_scale, ← e]; push_cast; ring
theorem Tv_self (a : Co2) : Tv a a [] := fun σ => by
  have h := Wf_skew maj₀ σ 0 (crC a (Lp σ)) (crC a (Lp σ))
  rw [gt_diag, val_nil, show rp (crC a (Lp σ)) (Wf th σ 0 (crC a (Lp σ))) = 0 by linarith]; ring

def cores : List Co2 := odd7 ++ even5
theorem split_prs : ∀ a ∈ cores, ∀ b ∈ cores, evn a b = true → a = b ∨ (a ≠ b ∧ (a, b) ∈ prs) ∨ (a ≠ b ∧ (a, b) ∉ prs ∧ (b, a) ∈ prs) := by decide +kernel
theorem okF_prs : ∀ p ∈ prs, okF p.1.1 p.2.1 (p.1.2 + p.2.2) = true := by decide +kernel
theorem okF_self : ∀ a ∈ cores, okF a.1 a.1 (a.2 + a.2) = true := by decide +kernel
theorem self_prs : ∀ a ∈ cores, (a, a) ∉ prs := by decide +kernel
theorem elem_t {p : Co2 × Co2} (h : p ∈ prs) : prs.elem p = true := List.elem_iff.mpr h
theorem elem_f {p : Co2 × Co2} (h : p ∉ prs) : ¬ prs.elem p = true := fun k => h (List.elem_iff.mp k)
theorem nC_1 (a : Co2) : nC a a = sclR (1 / 2) (Dp (md a a)) := by unfold nC; rw [ite_eq_left rfl]
theorem nC_2 {a b : Co2} (n : a ≠ b) (h : prs.elem (a, b) = true) : nC a b = nuT a b := by unfold nC; rw [ite_eq_right n, ite_eq_left h]
theorem nC_3 {a b : Co2} (n : a ≠ b) (h : ¬ prs.elem (a, b) = true) (h' : prs.elem (b, a) = true) : nC a b = Dp (md b a) ++ sclR (-1) (nuT b a) := by unfold nC; rw [ite_eq_right n, ite_eq_right h, ite_eq_left h']
theorem tC_1 {a : Co2} (h : ¬ prs.elem (a, a) = true) : tC a a = [] := by unfold tC; rw [ite_eq_right h, ite_eq_right h]
theorem tC_2 {a b : Co2} (h : prs.elem (a, b) = true) : tC a b = tT a b := by unfold tC; rw [ite_eq_left h]
theorem tC_3 {a b : Co2} (h : ¬ prs.elem (a, b) = true) (h' : prs.elem (b, a) = true) : tC a b = sclR (-1) (tT b a) := by unfold tC; rw [ite_eq_right h, ite_eq_left h']
attribute [local irreducible] prs nuT tT nC tC md Dp cores
/-- **All ordered pairs of equal parity**, `ν`. -/
theorem Nv_all (h : ∀ p ∈ prs, Nv p.1 p.2 (nuT p.1 p.2)) {a b : Co2} (ha : a ∈ cores) (hb : b ∈ cores) (e : evn a b = true) : Nv a b (nC a b) := by
  rcases split_prs a ha b hb e with rfl | ⟨n, m⟩ | ⟨n, m, m'⟩
  · rw [nC_1]; exact Nv_self (okF_self a ha)
  · rw [nC_2 n (elem_t m)]; exact h (a, b) m
  · rw [nC_3 n (elem_f m) (elem_t m')]; exact Nv_rev (okF_prs (b, a) m') (h (b, a) m')
/-- **All ordered pairs of equal parity**, `t`. -/
theorem Tv_all (h : ∀ p ∈ prs, Tv p.1 p.2 (tT p.1 p.2)) {a b : Co2} (ha : a ∈ cores) (hb : b ∈ cores) (e : evn a b = true) : Tv a b (tC a b) := by
  rcases split_prs a ha b hb e with rfl | ⟨n, m⟩ | ⟨n, m, m'⟩
  · rw [tC_1 (elem_f (self_prs a ha))]; exact Tv_self a
  · rw [tC_2 (elem_t m)]; exact h (a, b) m
  · rw [tC_3 (elem_f m) (elem_t m')]; exact Tv_rev (h (b, a) m')

#print axioms nu_pair
#print axioms t_pair
#print axioms v_pair
#print axioms phi_pt
#print axioms Nv_all
#print axioms Tv_all
end
end FCP.DirTables
