import TauBeta
import AngTables
import SecTables

/-! LOCAL CANDIDATE, not qualified. The section totals `τ` and `β` from the core tables.

`sm_dir`: the derivative of `s^a u^b` at a diagonal point in every direction. **`tau_row`**, **`beta_row`**: product rule for rows `s^a u^b P`, with the
proved tables of `⟨P, Q⟩`, `ν` and `t`. `tcR`, `bcR`: the resulting lists. **`tau_sec`**, **`beta_sec`**: the totals of two sections are the lists `tcS`,
`bcS` at every configuration, for equal parity, from the tables of the twelve cores (`TT`, `BB'`). -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.SecTB
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.MatField FCP.LineRule FCP.WardDiag FCP.PairCov FCP.GenAct FCP.TauBeta FCP.AngTables
open FCP.PureRecords FCP.MixedRecords FCP.HigherMoments FCP.InvariantPowers FCP.SeedMoments FCP.PotOp FCP.CoreShape FCP.QuarticForm FCP.DiagonalForm FCP.SectionParity FCP.BetaParity FCP.ConsumerBridge FCP.DirTables
open FCP.TriangleGauge (sp)
open FCP.BFSSFixed52ChargeIBP (ed)
open FCP.BFSSP3AuxHardyG18HBD8 (orbitalPlaneIsometry)
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-! ### The invariants in every direction -/
theorem dot_dir (x : Pt) (i : Fin 9) (c a b : Fin 3) : HasDerivAt (fun t : ℝ => dot (cl (fun p => x p + t * if p = (i, c) then 1 else 0) a) (cl (fun p => x p + t * if p = (i, c) then 1 else 0) b))
    ((if a = c then x (i, b) else 0) + if b = c then x (i, a) else 0) 0 := by
  have l (p : Fin 9 × Fin 3) : HasDerivAt (fun t : ℝ => x p + t * if p = (i, c) then 1 else 0) (if p = (i, c) then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if p = (i, c) then (1 : ℝ) else 0)).const_add (x p)
  have s := HasDerivAt.fun_sum (u := univ) fun k _ => (l (k, a)).mul (l (k, b))
  refine (s.congr_deriv ?_)
  simp only [zero_mul, add_zero, sum_add_distrib, Prod.mk.injEq]
  congr 1
  · rw [sum_eq_single i (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ _) h)]
    split_ifs <;> simp_all
  · rw [sum_eq_single i (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ _) h)]
    split_ifs <;> simp_all
/-- The factor of the gradient: `∂_(i,c) (s^a u^b) = x_(i,c) G(σ_c²)` at a diagonal point. -/
def Gs (e : Ix) (σ : Fin 3 → ℝ) (y : ℝ) : ℝ := 2 * e.1 * sm (e.1 - 1, e.2.1, 0) (lit σ) + 2 * e.2.1 * sm (e.1 + 1, e.2.1 - 1, 0) (lit σ) - 2 * e.2.1 * sm (e.1, e.2.1 - 1, 0) (lit σ) * y
theorem sm_line (a b : ℕ) (σ : Fin 3 → ℝ) (i : Fin 9) (c : Fin 3) :
    HasDerivAt (fun t : ℝ => sm (a, b, 0) (fun p => lit σ p + t * if p = (i, c) then 1 else 0)) (lit σ (i, c) * Gs (a, b, 0) σ (σ c ^ 2)) 0 := by
  have z (a b : Fin 3) := dot_dir (lit σ) i c a b
  have v0 (a b : Fin 3) : dot (cl (fun p => lit σ p + (0 : ℝ) * if p = (i, c) then 1 else 0) a) (cl (fun p => lit σ p + (0 : ℝ) * if p = (i, c) then 1 else 0) b) = if a = b then σ a ^ 2 else 0 := by
    simp only [zero_mul, add_zero]; exact dot_lit σ a b
  have hs := ((z 0 0).add (z 1 1)).add (z 2 2)
  have hu := ((((z 0 0).mul (z 1 1)).sub ((z 0 1).pow 2)).add (((z 0 0).mul (z 2 2)).sub ((z 0 2).pow 2))).add (((z 1 1).mul (z 2 2)).sub ((z 1 2).pow 2))
  have ls : (fun t : ℝ => ss (fun p => lit σ p + t * if p = (i, c) then 1 else 0)) = _ := funext fun t => ss_eq _
  have lu : (fun t : ℝ => uu (fun p => lit σ p + t * if p = (i, c) then 1 else 0)) = _ := funext fun t => uu_eq _
  have hs' : HasDerivAt (fun t : ℝ => ss (fun p => lit σ p + t * if p = (i, c) then 1 else 0)) (2 * lit σ (i, c)) 0 := by
    rw [ls]; refine hs.congr_deriv ?_
    fin_cases c <;> simp <;> ring
  have hu' : HasDerivAt (fun t : ℝ => uu (fun p => lit σ p + t * if p = (i, c) then 1 else 0)) (2 * lit σ (i, c) * (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 - σ c ^ 2)) 0 := by
    rw [lu]; refine hu.congr_deriv ?_
    simp only [v0]
    fin_cases c <;> simp <;> ring
  have h := (hs'.pow a).mul (hu'.pow b)
  have e : (fun t : ℝ => sm (a, b, 0) (fun p => lit σ p + t * if p = (i, c) then 1 else 0)) = fun t => ss (fun p => lit σ p + t * if p = (i, c) then 1 else 0) ^ a * uu (fun p => lit σ p + t * if p = (i, c) then 1 else 0) ^ b := by
    funext t; unfold sm; rw [pow_zero, mul_one]
  rw [e]; refine h.congr_deriv ?_
  have c0 : (fun p => lit σ p + (0 : ℝ) * if p = (i, c) then 1 else 0) = lit σ := by funext p; rw [zero_mul, add_zero]
  dsimp only [Pi.pow_apply]
  rw [c0]
  have s0 : ss (lit σ) = σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 := by
    have := sm_lit (1, 0, 0) σ; unfold sm at this; simpa using this
  unfold Gs sm; dsimp only; rw [← s0, pow_succ]; simp only [pow_zero, mul_one]
  rcases b with _ | b
  · simp; ring
  · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- **Derivatives of a row.** -/
theorem row_dir {P R : Es → V} (gP : P.HasTemperateGrowth) (gR : R.HasTemperateGrowth) (a b : ℕ) (h : ∀ x, R x = sm (a, b, 0) x.ofLp • P x) (σ : Fin 3 → ℝ) (i : Fin 9) (c : Fin 3) :
    fderiv ℝ R (Lp σ) (ed (i, c)) = sm (a, b, 0) (lit σ) • fderiv ℝ P (Lp σ) (ed (i, c)) + (lit σ (i, c) * Gs (a, b, 0) σ (σ c ^ 2)) • P (Lp σ) := by
  have ln : HasDerivAt (fun t : ℝ => Lp σ + t • (ed (i, c) : Es)) (ed (i, c)) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ed (i, c) : Es)).const_add (Lp σ)
  have z : Lp σ + (0 : ℝ) • (ed (i, c) : Es) = Lp σ := by rw [zero_smul, add_zero]
  have d {F : Es → V} (g : F.HasTemperateGrowth) : HasDerivAt (fun t : ℝ => F (Lp σ + t • (ed (i, c) : Es))) (fderiv ℝ F (Lp σ) (ed (i, c))) 0 := by
    have k := (g.1.differentiable (by simp) (Lp σ + (0 : ℝ) • (ed (i, c) : Es))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ln
    rw [z] at k; exact k
  have co (t : ℝ) : (Lp σ + t • (ed (i, c) : Es)).ofLp = fun p => lit σ p + t * if p = (i, c) then 1 else 0 := by
    funext p; change lit σ p + t * (ed (i, c) : Es) p = _; rw [ed_ap]
  have m := (sm_line a b σ i c).smul (d gP)
  have e : (fun t : ℝ => R (Lp σ + t • (ed (i, c) : Es))) = fun t => sm (a, b, 0) (fun p => lit σ p + t * if p = (i, c) then 1 else 0) • P (Lp σ + t • (ed (i, c) : Es)) := funext fun t => by rw [h, co]
  have k := d gR
  rw [e] at k
  have u := k.unique m
  rw [z] at u; rw [u]
  have c0 : (fun p => lit σ p + (0 : ℝ) * if p = (i, c) then 1 else 0) = lit σ := by funext p; rw [zero_mul, add_zero]
  rw [c0]
/-- Sums over directions with a factor `x_(i,c)`. -/
theorem lit_sum (σ : Fin 3 → ℝ) (F : Fin 9 × Fin 3 → ℝ) : ∑ e, lit σ e * F e = ∑ c, σ c * F (sp c, c) := by
  have h := sum_lit σ F
  simp only [smul_eq_mul] at h; exact h
/-- `τ` of two rows. -/
theorem gT_row {P Q R S : Es → V} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) (gR : R.HasTemperateGrowth) (gS : S.HasTemperateGrowth) (a b a' b' : ℕ)
    (h : ∀ x, R x = sm (a, b, 0) x.ofLp • P x) (h' : ∀ x, S x = sm (a', b', 0) x.ofLp • Q x) (σ : Fin 3 → ℝ) :
    gT R S (Lp σ) = sm (a, b, 0) (lit σ) * sm (a', b', 0) (lit σ) * gT P Q (Lp σ) +
      (sm (a', b', 0) (lit σ) * ∑ c, Gs (a, b, 0) σ (σ c ^ 2) * (σ c * rp (P (Lp σ)) (dP Q (sp c, c) (Lp σ))) + sm (a, b, 0) (lit σ) * ∑ c, Gs (a', b', 0) σ (σ c ^ 2) * (σ c * rp (Q (Lp σ)) (dP P (sp c, c) (Lp σ))) +
        ∑ c, σ c ^ 2 * (Gs (a, b, 0) σ (σ c ^ 2) * Gs (a', b', 0) σ (σ c ^ 2)) * rp (P (Lp σ)) (Q (Lp σ))) := by
  have t (e : Fin 9 × Fin 3) : rp (dP R e (Lp σ)) (dP S e (Lp σ)) = sm (a, b, 0) (lit σ) * sm (a', b', 0) (lit σ) * rp (dP P e (Lp σ)) (dP Q e (Lp σ)) +
      lit σ e * (sm (a', b', 0) (lit σ) * (Gs (a, b, 0) σ (σ e.2 ^ 2) * rp (P (Lp σ)) (dP Q e (Lp σ))) + sm (a, b, 0) (lit σ) * (Gs (a', b', 0) σ (σ e.2 ^ 2) * rp (Q (Lp σ)) (dP P e (Lp σ))) +
        lit σ e * (Gs (a, b, 0) σ (σ e.2 ^ 2) * Gs (a', b', 0) σ (σ e.2 ^ 2) * rp (P (Lp σ)) (Q (Lp σ)))) := by
    obtain ⟨i, c⟩ := e
    unfold dP; rw [row_dir gP gR a b h, row_dir gQ gS a' b' h']
    rw [rp_add_left, rp_add_right, rp_add_right, rp_smul_left, rp_smul_right, rp_smul_left, rp_smul_right, rp_smul_left, rp_smul_right, rp_smul_left, rp_smul_right, ReducedTrial.rp_comm (fderiv ℝ P (Lp σ) (ed (i, c))) (Q (Lp σ))]; ring
  unfold gT; simp only [t]
  rw [sum_add_distrib, ← mul_sum, lit_sum]
  congr 1
  have l (c : Fin 3) : lit σ (sp c, c) = σ c := by rw [lit_sp, ite_eq_left rfl]
  simp only [l, mul_add, sum_add_distrib, mul_sum]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> exact sum_congr rfl fun c _ => by ring
/-- `β` of two rows. -/
theorem gB_row {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} {P Q R S : Es → V} (gQ : Q.HasTemperateGrowth) (gS : S.HasTemperateGrowth) (a b a' b' : ℕ)
    (h : ∀ x, R x = sm (a, b, 0) x.ofLp • P x) (h' : ∀ x, S x = sm (a', b', 0) x.ofLp • Q x) (σ : Fin 3 → ℝ) :
    gB T R S (Lp σ) = sm (a, b, 0) (lit σ) * sm (a', b', 0) (lit σ) * gB T P Q (Lp σ) + sm (a, b, 0) (lit σ) * ∑ c, Gs (a', b', 0) σ (σ c ^ 2) * (σ c * tB T (P (Lp σ)) (Q (Lp σ)) (Lp σ) (sp c, c)) := by
  have t (e : Fin 9 × Fin 3) : rp (R (Lp σ)) (Bt T (Lp σ) e (dP S e (Lp σ))) = sm (a, b, 0) (lit σ) * sm (a', b', 0) (lit σ) * rp (P (Lp σ)) (Bt T (Lp σ) e (dP Q e (Lp σ))) +
      lit σ e * (sm (a, b, 0) (lit σ) * (Gs (a', b', 0) σ (σ e.2 ^ 2) * tB T (P (Lp σ)) (Q (Lp σ)) (Lp σ) e)) := by
    obtain ⟨i, c⟩ := e
    unfold dP tB; rw [row_dir gQ gS a' b' h', h]
    rw [map_add, rp_add_right, clm_real, clm_real, rp_smul_left, rp_smul_left, rp_smul_right, rp_smul_right]
    rw [show (Lp σ).ofLp = lit σ from rfl]; ring
  unfold gB; simp only [t]
  rw [sum_add_distrib, ← mul_sum, lit_sum]
  congr 1
  rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
end Generic

/-! ### Lists -/
/-- `Σ_c σ_c^(2 p)`. -/
def pwL : ℕ → Poly
  | 0 => [((0, 0, 0), 3)]
  | 1 => [((1, 0, 0), 1)]
  | 2 => [((2, 0, 0), 1), ((0, 1, 0), -2)]
  | _ => [((3, 0, 0), 1), ((1, 1, 0), -3), ((0, 0, 1), 3)]
def shP (q : ℚ) (e : Ix) (L : Poly) : Poly := L.map fun r => ((r.1.1 + e.1, r.1.2.1 + e.2.1, r.1.2.2 + e.2.2), q * r.2)
def trP (M : List MRow) : Poly := M.flatMap fun r => shP r.2.2 r.1 (pwL r.2.1)
def okp (M : List MRow) : Bool := M.all fun r => Nat.ble r.2.1 3
/-- Entrywise product. -/
def muR (M N : List MRow) : List MRow := M.flatMap fun r => N.map fun q => ((r.1.1 + q.1.1, r.1.2.1 + q.1.2.1, r.1.2.2 + q.1.2.2), r.2.1 + q.2.1, r.2.2 * q.2.2)
def gL2 (a b : ℕ) : List MRow := [((a - 1, b, 0), 0, 2 * a), ((a + 1, b - 1, 0), 0, 2 * b), ((a, b - 1, 0), 1, -2 * b)]
theorem evp_nil (x : Pt) : evp [] x = 0 := rfl
theorem evp_cons (r : Ix × ℚ) (L : Poly) (x : Pt) : evp (r :: L) x = (r.2 : ℝ) * sm r.1 x + evp L x := by unfold evp; rw [List.map_cons, List.sum_cons]
theorem evp_app (L L' : Poly) (x : Pt) : evp (L ++ L') x = evp L x + evp L' x := by unfold evp; rw [List.map_append, List.sum_append]
theorem sm3 (e e' : Ix) (x : Pt) : sm (e.1 + e'.1, e.2.1 + e'.2.1, e.2.2 + e'.2.2) x = sm e x * sm e' x := by unfold sm; simp only [pow_add]; ring
theorem evp_shP (q : ℚ) (e : Ix) (x : Pt) : ∀ L : Poly, evp (shP q e L) x = q * sm e x * evp L x
  | [] => by unfold shP; rw [List.map_nil, evp_nil, mul_zero]
  | r :: L => by
    have ih := evp_shP q e x L
    unfold shP at ih ⊢; rw [List.map_cons, evp_cons, ih, evp_cons, sm3]; push_cast; ring
/-- The `(c, c)` entry of a list at a diagonal point. -/
def me (M : List MRow) (σ : Fin 3 → ℝ) (c : Fin 3) : ℝ := (M.map fun r => (r.2.2 : ℝ) * sm r.1 (lit σ) * (σ c ^ 2) ^ r.2.1).sum
theorem me_cons (r : MRow) (M σ c) : me (r :: M) σ c = (r.2.2 : ℝ) * sm r.1 (lit σ) * (σ c ^ 2) ^ r.2.1 + me M σ c := by unfold me; rw [List.map_cons, List.sum_cons]
theorem me_app (M N σ c) : me (M ++ N) σ c = me M σ c + me N σ c := by unfold me; rw [List.map_append, List.sum_append]
theorem me_mat (M σ c) : mat M (lit σ) c c = me M σ c := mat_lit M σ c
theorem pw_eq (σ : Fin 3 → ℝ) : ∀ p, p ≤ 3 → ∑ c, (σ c ^ 2) ^ p = evp (pwL p) (lit σ) := by
  intro p hp; interval_cases p <;> (unfold pwL evp; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sm_lit, Fin.sum_univ_three]; push_cast; ring)
theorem trP_eq (σ : Fin 3 → ℝ) : ∀ {M : List MRow}, okp M = true → ∑ c, me M σ c = evp (trP M) (lit σ)
  | [], _ => by unfold trP me evp; simp
  | r :: M, h => by
    have h' : (Nat.ble r.2.1 3 && okp M) = true := h
    rw [Bool.and_eq_true] at h'
    have e : trP (r :: M) = shP r.2.2 r.1 (pwL r.2.1) ++ trP M := by unfold trP; rw [List.flatMap_cons]
    rw [e, evp_app, evp_shP, ← trP_eq σ h'.2, ← pw_eq σ _ (Nat.le_of_ble_eq_true h'.1), mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => me_cons _ _ _ _
theorem muR_eq (N : List MRow) (σ c) : ∀ M : List MRow, me (muR M N) σ c = me M σ c * me N σ c
  | [] => by unfold muR me; simp
  | r :: M => by
    have e : muR (r :: M) N = (N.map fun q => ((r.1.1 + q.1.1, r.1.2.1 + q.1.2.1, r.1.2.2 + q.1.2.2), r.2.1 + q.2.1, r.2.2 * q.2.2)) ++ muR M N := by unfold muR; rw [List.flatMap_cons]
    rw [e, me_app, muR_eq N σ c M, me_cons, add_mul]; congr 1
    induction N with
    | nil => unfold me; simp
    | cons q N ih => rw [List.map_cons, me_cons, me_cons, ih (by unfold muR; rw [List.flatMap_cons]), sm3]; push_cast; rw [pow_add]; ring
theorem gL_eq (a b : ℕ) (σ c) : me (gL2 a b) σ c = Gs (a, b, 0) σ (σ c ^ 2) := by unfold me gL2 Gs; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

/-! ### Rows of the literal sections -/
/-- The core tables, all ordered pairs of equal parity. -/
def tauC (a b : Co2) : Poly := match tauT a b with | [] => tauT b a | L => L
def TT (a b : Co2) : Prop := ∀ x, tt a b x = evp (tauC a b) x
def BB' (a b : Co2) : Prop := ∀ x, bb a b x = evp (betT a b) x
def tcR (ρ ρ' : BFSSFixed52.Row) : Poly :=
  shP 1 (ρ.sPower + ρ'.sPower, ρ.uPower + ρ'.uPower, 0) (tauC (rc ρ) (rc ρ')) ++ (shP 1 (ρ'.sPower, ρ'.uPower, 0) (trP (muR (gL2 ρ.sPower ρ.uPower) (nC (rc ρ) (rc ρ')))) ++
    (shP 1 (ρ.sPower, ρ.uPower, 0) (trP (muR (gL2 ρ'.sPower ρ'.uPower) (nC (rc ρ') (rc ρ)))) ++
      (md (rc ρ) (rc ρ')).flatMap fun m => shP m.2 m.1 (trP (muR [((0, 0, 0), 1, 1)] (muR (gL2 ρ.sPower ρ.uPower) (gL2 ρ'.sPower ρ'.uPower))))))
def bcR (ρ ρ' : BFSSFixed52.Row) : Poly :=
  shP 1 (ρ.sPower + ρ'.sPower, ρ.uPower + ρ'.uPower, 0) (betT (rc ρ) (rc ρ')) ++ shP 1 (ρ.sPower, ρ.uPower, 0) (trP (muR (gL2 ρ'.sPower ρ'.uPower) (tC (rc ρ) (rc ρ'))))
/-- Everything checked by the kernel for a pair of rows. -/
def rok (ρ ρ' : BFSSFixed52.Row) : Bool := okF ρ.family ρ'.family (ρ.power + ρ'.power) && (okp (muR (gL2 ρ.sPower ρ.uPower) (nC (rc ρ) (rc ρ'))) && (okp (muR (gL2 ρ'.sPower ρ'.uPower) (nC (rc ρ') (rc ρ))) &&
  (okp (muR [((0, 0, 0), 1, 1)] (muR (gL2 ρ.sPower ρ.uPower) (gL2 ρ'.sPower ρ'.uPower))) && okp (muR (gL2 ρ'.sPower ρ'.uPower) (tC (rc ρ) (rc ρ'))))))
theorem Nv_c {a b : Co2} {R : List MRow} (h : Nv a b R) (σ : Fin 3 → ℝ) (c : Fin 3) : σ c * rp (crC a (Lp σ)) (dP (crC b) (sp c, c) (Lp σ)) = me R σ c := by
  have k := cof_eq (gn_Co (cr_cont a) (cr_growth b) (core_cov a.1 a.2) (core_cov b.1 b.2) (FCP.ConsumerNT.core_GC a.1 a.2) (FCP.ConsumerNT.core_GC b.1 b.2)) R (fun σ => (h σ).trans (val_mat R σ).symm) (lit σ) c c
  rw [cof_lit', me_mat] at k; exact k
theorem Tv_c {a b : Co2} {R : List MRow} (h : Tv a b R) (σ : Fin 3 → ℝ) (c : Fin 3) : σ c * tB Tnn (crC a (Lp σ)) (crC b (Lp σ)) (Lp σ) (sp c, c) = me R σ c := by
  have k := cof_eq (gt_Co (cr_cont a) (cr_cont b) (core_cov a.1 a.2) (core_cov b.1 b.2) (FCP.ConsumerNT.core_GC a.1 a.2) (FCP.ConsumerNT.core_GC b.1 b.2)) R (fun σ => (h σ).trans (val_mat R σ).symm) (lit σ) c c
  rw [cof_lit', me_mat] at k; exact k
theorem rowsm (ρ : BFSSFixed52.Row) (x : Boson 2) : rowP MP s₀ ρ x = sm (ρ.sPower, ρ.uPower, 0) x.ofLp • crC (rc ρ) x := row_sm ρ x
theorem evp_mul_flat (M : Poly) (L : Poly) (x : Pt) : evp (M.flatMap fun m => shP m.2 m.1 L) x = evp M x * evp L x := by
  induction M with
  | nil => rw [List.flatMap_nil, evp_nil, zero_mul]
  | cons m M ih => rw [List.flatMap_cons, evp_app, ih, evp_shP, evp_cons]; ring
/-- **`τ` of two rows.** -/
theorem tau_row {ρ ρ' : BFSSFixed52.Row} (h : TT (rc ρ) (rc ρ')) (n : Nv (rc ρ) (rc ρ') (nC (rc ρ) (rc ρ'))) (n' : Nv (rc ρ') (rc ρ) (nC (rc ρ') (rc ρ))) (ok : rok ρ ρ' = true) (σ : Fin 3 → ℝ) :
    gT (rowP MP s₀ ρ) (rowP MP s₀ ρ') (Lp σ) = evp (tcR ρ ρ') (lit σ) := by
  unfold rok at ok; simp only [Bool.and_eq_true] at ok
  obtain ⟨o0, o1, o2, o3, o4⟩ := ok
  rw [gT_row (cr_growth (rc ρ)) (cr_growth (rc ρ')) (rowP_growth MP s₀ ρ) (rowP_growth MP s₀ ρ') ρ.sPower ρ.uPower ρ'.sPower ρ'.uPower (rowsm ρ) (rowsm ρ')]
  have m : rp (crC (rc ρ) (Lp σ)) (crC (rc ρ') (Lp σ)) = evp (md (rc ρ) (rc ρ')) (lit σ) := (md_eval (a := rc ρ) (b := rc ρ') o0 (Lp σ)).trans (evp_eq _ _)
  have t : gT (crC (rc ρ)) (crC (rc ρ')) (Lp σ) = evp (tauC (rc ρ) (rc ρ')) (lit σ) := h (lit σ)
  simp only [Nv_c n, Nv_c n', ← gL_eq, ← muR_eq]
  rw [trP_eq σ o1, trP_eq σ o2, ← sum_mul]
  have s : ∑ c, σ c ^ 2 * me (muR (gL2 ρ.sPower ρ.uPower) (gL2 ρ'.sPower ρ'.uPower)) σ c = evp (trP (muR [((0, 0, 0), 1, 1)] (muR (gL2 ρ.sPower ρ.uPower) (gL2 ρ'.sPower ρ'.uPower)))) (lit σ) := by
    rw [← trP_eq σ o3]; refine sum_congr rfl fun c _ => ?_
    rw [muR_eq _ σ c [((0, 0, 0), 1, 1)]]
    have o : me [((0, 0, 0), 1, 1)] σ c = σ c ^ 2 := by
      rw [me_cons]; unfold me sm; simp only [List.map_nil, List.sum_nil, pow_zero, pow_one, mul_one, add_zero]; push_cast; rw [one_mul]
    rw [o]
  rw [s, m, t]; unfold tcR
  rw [evp_app, evp_app, evp_app, evp_shP, evp_shP, evp_shP, evp_mul_flat, sm_mul]; push_cast; ring
/-- **`β` of two rows.** -/
theorem beta_row {ρ ρ' : BFSSFixed52.Row} (h : BB' (rc ρ) (rc ρ')) (n : Tv (rc ρ) (rc ρ') (tC (rc ρ) (rc ρ'))) (ok : rok ρ ρ' = true) (σ : Fin 3 → ℝ) :
    gB Tnn (rowP MP s₀ ρ) (rowP MP s₀ ρ') (Lp σ) = evp (bcR ρ ρ') (lit σ) := by
  unfold rok at ok; simp only [Bool.and_eq_true] at ok
  obtain ⟨o0, o1, o2, o3, o4⟩ := ok
  have g := gB_row (T := Tnn) (P := crC (rc ρ)) (Q := crC (rc ρ')) (R := rowP MP s₀ ρ) (S := rowP MP s₀ ρ') (cr_growth (rc ρ')) (rowP_growth MP s₀ ρ') ρ.sPower ρ.uPower ρ'.sPower ρ'.uPower (rowsm ρ) (rowsm ρ') σ
  rw [g]
  have t : gB Tnn (crC (rc ρ)) (crC (rc ρ')) (Lp σ) = evp (betT (rc ρ) (rc ρ')) (lit σ) := h (lit σ)
  simp only [Tv_c n, ← gL_eq, ← muR_eq]
  rw [trP_eq σ o4, t]; unfold bcR
  rw [evp_app, evp_shP, evp_shP, sm_mul]; push_cast; ring

#print axioms tau_row
#print axioms beta_row
end
end FCP.SecTB
