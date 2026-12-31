import GramField
import BetaParity

/-! LOCAL CANDIDATE, not qualified. The first-order pairings of covariant fields turn with the configuration.

`gn P Q x e = Re ⟪P, ∂_e Q⟫` and `gt P Q x e = Re ⟪P, B_e(x) Q⟫` (`B` the correction operator of the weighted charge identity).
A field is covariant if it turns with a unitary under the eight planes (`Cov`, donor) and under half turns of the colours (`GC`).
**`gn_Co`**, **`gt_Co`**: both covectors satisfy `MatField.Co`, for any two covariant fields of temperate growth. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.PairCov
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.SectionParity FCP.BetaParity FCP.MatField FCP.DiagonalForm
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSFixed52ChargeIBP
open scoped InnerProductSpace

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- `⟨v, g⟩` for the derivative pairing. -/
theorem pr_gn (P Q : Eb → V) (x : Eb) (v : Pt) : pr v (fun e => rp (P x) (dP Q e x)) = rp (P x) (fderiv ℝ Q x (WithLp.toLp 2 v)) := by
  have : (WithLp.toLp 2 v : Eb) = ∑ e, v e • ed e := by ext i; simp [ed, Pi.single_apply, Finset.sum_apply]
  rw [this, map_sum, rp_sum_r]; unfold pr
  exact sum_congr rfl fun e _ => by rw [map_smul, rp_smul_right]; rfl

theorem gn_turn {P Q : Eb → V} (gQ : Q.HasTemperateGrowth) (U : V →L[ℂ] V) (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) (R : Eb ≃ₗᵢ[ℝ] Eb)
    (hP : ∀ x, U (P (R x)) = P x) (hQ : ∀ x, U (Q (R x)) = Q x) (x v : Eb) : rp (P (R x)) (fderiv ℝ Q (R x) (R v)) = rp (P x) (fderiv ℝ Q x v) := by
  rw [← rp_unitary U iU, hP, dP_cov gQ U R hQ]

/-- `Σ_e y_e B_e(x)` as a trace of charges. -/
theorem pr_gt {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) (p w : V) (x : Eb) (v : Pt) :
    pr v (fun e => rp p (Bt T x e w)) = ∑ s, rp (Ty T s x p) (Ty T s (WithLp.toLp 2 v) w) - 16 * (∑ e, v e * x e) * rp p w := by
  have sa (s d) (a b : V) : rp a (T s d b) = rp (T s d a) b := by
    unfold rp; conv_lhs => rw [← ha s d]
    rw [ContinuousLinearMap.adjoint_inner_right]
  have b (e) : rp p (Bt T x e w) = ∑ s, rp (Ty T s x p) (T s e w) - 16 * (x e * rp p w) := by
    unfold Bt
    have h1 : ((∑ d, (x d : ℂ) • Aop T d e) - ((16 * x e : ℝ) : ℂ) • (1 : V →L[ℂ] V)) w = ∑ d, x d • ∑ s, T s d (T s e w) - (16 * x e) • w := by
      rw [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, Complex.coe_smul]
      congr 1
      refine sum_congr rfl fun d _ => ?_
      rw [_root_.smul_apply, Complex.coe_smul]; unfold Aop; rw [_root_.sum_apply]
      exact congrArg _ (sum_congr rfl fun s _ => by rw [ha]; rfl)
    rw [h1, rp_sub_right, rp_smul_right, rp_sum_r]
    have h2 (s) : rp (Ty T s x p) (T s e w) = ∑ d, x d * rp p (T s d (T s e w)) := by
      unfold Ty; rw [rp_sum_l]; exact sum_congr rfl fun d _ => by rw [rp_smul_left, sa s d p]
    simp only [h2, rp_smul_right, rp_sum_r, mul_sum]
    rw [sum_comm]; ring
  unfold pr; simp only [b, mul_sub, sum_sub_distrib]
  congr 1
  · simp only [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
    unfold Ty; rw [rp_sum_r]; exact sum_congr rfl fun e _ => by rw [rp_smul_right]
  · rw [mul_sum, sum_mul]; exact sum_congr rfl fun e _ => by ring

theorem gt_turn {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) (U : V →L[ℂ] V) (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ)
    {O : Matrix (Fin 16) (Fin 16) ℝ} (hO : O * O.transpose = 1) (R : Eb ≃ₗᵢ[ℝ] Eb) (c : ∀ s y w, U (Ty T s (R y) w) = ∑ r, O r s • Ty T r y (U w))
    {p w p' w' : V} (hp : U p' = p) (hw : U w' = w) (x v : Eb) :
    pr (R v).ofLp (fun e => rp p' (Bt T (R x) e w')) = pr v.ofLp (fun e => rp p (Bt T x e w)) := by
  have o (r r' : Fin 16) : ∑ s, O r s * O r' s = if r = r' then 1 else 0 := by
    have := congrFun (congrFun hO r) r'
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  rw [pr_gt ha, pr_gt ha]
  have i : ∑ e, (R v).ofLp e * (R x) e = ∑ e, v.ofLp e * x e := by
    have h := R.inner_map_map x v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h; exact h
  congr 1
  · have t (s) : rp (Ty T s (R x) p') (Ty T s (WithLp.toLp 2 (R v).ofLp) w') = ∑ r, ∑ r', O r s * O r' s * rp (Ty T r x p) (Ty T r' v w) := by
      rw [← rp_unitary U iU, c]
      have : U (Ty T s (WithLp.toLp 2 (R v).ofLp) w') = ∑ r, O r s • Ty T r v (U w') := c s v w'
      rw [this, hp, hw, rp_sum_l]; refine sum_congr rfl fun r _ => ?_
      rw [rp_smul_left, rp_sum_r, mul_sum]; exact sum_congr rfl fun r' _ => by rw [rp_smul_right]; ring
    simp only [t]
    rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]; simp only [← sum_mul, o, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  · rw [i, ← rp_unitary U iU, hp, hw]

/-- The covector of `B`, for fixed vectors. -/
def tB {S ι : Type*} [Fintype S] [Fintype ι] [DecidableEq ι] (T : S → ι → V →L[ℂ] V) (p w : V) (x : EuclideanSpace ℝ ι) : ι → ℝ := fun e => rp p (Bt T x e w)

/-- The coercions between the two forms of a configuration, in a symbolic space. -/
theorem tB_lp (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (P Q : Eb → V) (x : Eb) (e : Fin 9 × Fin 3) :
    tB T (P (WithLp.toLp 2 x.ofLp)) (Q (WithLp.toLp 2 x.ofLp)) (WithLp.toLp 2 x.ofLp) e = tB T (P x) (Q x) x e := rfl
/-- The case without mixing of the charges. -/
theorem gt_turn_col {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) {U : V →L[ℂ] V} (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ)
    (R : Eb ≃ₗᵢ[ℝ] Eb) (c : ∀ s y w, U (Ty T s (R y) w) = Ty T s y (U w)) {p w p' w' : V} (hp : U p' = p) (hw : U w' = w) (x v : Eb) :
    pr (R v).ofLp (tB T p' w' (R x)) = pr v.ofLp (tB T p w x) :=
  gt_turn ha U iU (O := 1) (by rw [Matrix.transpose_one, mul_one]) R (fun s y w => by
    rw [c]; simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]) hp hw x v

/-- The same for charges built from `θ` and `γ`, under a spatial isometry. -/
theorem gt_turn_row {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V}
    (hT : ∀ s d w, T s d w = Tg γ θ s d w) (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) {U : V →L[ℂ] V} (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ)
    {O : Matrix (Fin 16) (Fin 16) ℝ} (hO : O * O.transpose = 1) {S : Matrix (Fin 9) (Fin 9) ℝ}
    (hU : ∀ b B w, U (θ b B w) = ∑ a, O a b • θ a B (U w)) (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose))
    (R : Eb ≃ₗᵢ[ℝ] Eb) (hR : ∀ x k C, R x (k, C) = ∑ l, S l k * x (l, C)) {p w p' w' : V} (hp : U p' = p) (hw : U w' = w) (x v : Eb) :
    pr (R v).ofLp (tB T p' w' (R x)) = pr v.ofLp (tB T p w x) :=
  gt_turn ha U iU hO R (charge_cov hT hU hγ (R := R) hR) hp hw x v

theorem Ty_cont (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (e : Fin 9 × Fin 3) : Continuous fun x : Eb => Bt T x e := by
  unfold Bt
  refine Continuous.sub (continuous_finsetSum _ fun d _ => ?_) ?_
  · exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) d).continuous).smul continuous_const
  · exact (Complex.continuous_ofReal.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) e).continuous)).smul continuous_const
theorem gt_cont (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (e : Fin 9 × Fin 3) {P Q : Eb → V} (hP : Continuous P) (hQ : Continuous Q) : Continuous fun x => rp (P x) (Bt T x e (Q x)) :=
  FCP.CoreShape.cont_rp hP ((Ty_cont T e).clm_apply hQ)
theorem gn_cont (e : Fin 9 × Fin 3) {P Q : Eb → V} (hP : Continuous P) (hQ : Q.HasTemperateGrowth) : Continuous fun x => rp (P x) (dP Q e x) :=
  FCP.CoreShape.cont_rp hP ((hQ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
end Generic

/-! ### The literal case -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-- Covariance under half turns of the colours. -/
def GC (P : Boson 2 → Fermion 2) : Prop := ∀ (u : GaugeGroup 2) x, P ((GD).boson u x) = (GD).fermion u (P x)

theorem neg_unit {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) : ∑ b, (-m b) ^ 2 = 1 := by simpa using h
/-- The element of the half turn. -/
def hg (m : Fin 3 → ℝ) (h : ∑ b, m b ^ 2 = 1) : GaugeGroup 2 := ⟨FCP.Transport.half m, FCP.Transport.half_mem h⟩
theorem ht_ht {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : FCP.CoreShape.ht (fun b => -m b) (FCP.CoreShape.ht m x) = x := by
  funext ⟨i, j⟩
  rw [ht_col]; simp only [ht_col, mul_sum]
  rw [sum_comm]
  have e (c : Fin 3) : ∑ a, hm (fun b => -m b) j a * (hm m a c * x (i, c)) = (if j = c then 1 else 0) * x (i, c) := by
    rw [← hm_orth h j c, sum_mul]; refine sum_congr rfl fun a _ => ?_
    unfold hm; simp only [eq_comm (a := j)]; ring
  simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
theorem boson_half {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Boson 2) : (GD).boson (hg m h) x = WithLp.toLp 2 (FCP.CoreShape.ht m x.ofLp) := congrArg (WithLp.toLp 2) (FCP.CoreShape.half_boson h x)

/-- The unitary that undoes the half turn. -/
def Uh (m : Fin 3 → ℝ) (h : ∑ b, m b ^ 2 = 1) : Fermion 2 →L[ℂ] Fermion 2 := ((GD).fermion (hg (fun b => -m b) (neg_unit h))).toContinuousLinearEquiv.toContinuousLinearMap
theorem Uh_apply (m : Fin 3 → ℝ) (h : ∑ b, m b ^ 2 = 1) (w : Fermion 2) : Uh m h w = (GD).fermion (hg (fun b => -m b) (neg_unit h)) w := rfl
theorem Uh_inner (m : Fin 3 → ℝ) (h : ∑ b, m b ^ 2 = 1) (a b : Fermion 2) : ⟪Uh m h a, Uh m h b⟫_ℂ = ⟪a, b⟫_ℂ := LinearIsometryEquiv.inner_map_map _ a b
theorem Uh_field {P : Boson 2 → Fermion 2} (hP : GC P) (m : Fin 3 → ℝ) (h : ∑ b, m b ^ 2 = 1) (x : Boson 2) : Uh m h (P ((GD).boson (hg m h) x)) = P x := by
  rw [Uh_apply, ← hP, boson_half, boson_half]
  exact congrArg (fun y => P (WithLp.toLp 2 y)) (ht_ht h x.ofLp)
theorem Uh_theta (m : Fin 3 → ℝ) (h : ∑ b, m b ^ 2 = 1) (b : Fin 16) (B : Fin 3) (w : Fermion 2) :
    Uh m h ((MP).theta b B w) = ∑ C, hm m B C • (MP).theta b C (Uh m h w) := by
  refine ((GD).fermion_adjoint _ b B w).trans (sum_congr rfl fun C _ => ?_)
  have e : (MP).adjointCoefficient (hg (fun b => -m b) (neg_unit h)) B C = hm m B C := by
    refine Eq.trans ?_ ((FCP.Transport.half_adjoint (neg_unit h) C B).trans ?_)
    · rfl
    · unfold hm; simp only [eq_comm (a := C)]; ring
  rw [e, Complex.coe_smul]; rfl

/-- The charges turn without mixing the spin. -/
theorem Uh_charge (m : Fin 3 → ℝ) (h : ∑ b, m b ^ 2 = 1) (s : Fin 16) (y : Boson 2) (w : Fermion 2) :
    Uh m h (Ty Tnn s ((GD).boson (hg m h) y) w) = Ty Tnn s y (Uh m h w) := by
  rw [boson_half]
  unfold Ty; rw [map_sum]
  have a (d : Fin 9 × Fin 3) : Uh m h (Tnn s d w) = ∑ C, hm m d.2 C • Tnn s (d.1, C) (Uh m h w) := by
    simp only [Tn_real]; unfold Tg
    rw [clm_real, map_sum]; simp only [clm_real, Uh_theta, smul_sum]
    rw [sum_comm]; refine sum_congr rfl fun C _ => sum_congr rfl fun b _ => ?_
    rw [smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
  simp only [clm_real, a]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have q (B : Fin 3) : (WithLp.toLp 2 (FCP.CoreShape.ht m y.ofLp) : Boson 2) (i, B) • ∑ C, hm m B C • Tnn s (i, C) (Uh m h w) = ∑ C, (hm m B C * ∑ D, hm m B D * y (i, D)) • Tnn s (i, C) (Uh m h w) := by
    rw [smul_sum]; refine sum_congr rfl fun C _ => ?_
    rw [smul_smul]; congr 1
    change FCP.CoreShape.ht m y.ofLp (i, B) * _ = _
    rw [ht_col, mul_comm]
  dsimp only; simp only [q]
  rw [sum_comm]; refine sum_congr rfl fun C _ => ?_
  rw [← sum_smul]; congr 1
  simp only [mul_sum]; rw [sum_comm]
  have e (D : Fin 3) : ∑ B, hm m B C * (hm m B D * y (i, D)) = (if C = D then 1 else 0) * y (i, D) := by
    rw [← hm_orth h C D, sum_mul]; exact sum_congr rfl fun B _ => by ring
  simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-! ### The two covectors -/
def gn (P Q : Boson 2 → Fermion 2) (x : Pt) : Pt := fun e => rp (P (WithLp.toLp 2 x)) (dP Q e (WithLp.toLp 2 x))
def gt (P Q : Boson 2 → Fermion 2) (x : Pt) : Pt := tB Tnn (P (WithLp.toLp 2 x)) (Q (WithLp.toLp 2 x)) (WithLp.toLp 2 x)

theorem gt_at (P Q : Boson 2 → Fermion 2) (x : Boson 2) (e : Fin 9 × Fin 3) : gt P Q x.ofLp e = tB Tnn (P x) (Q x) x e := tB_lp Tnn P Q x e

theorem row_iso (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (y : Pt) : (WithLp.toLp 2 (rowRot i 8 t y) : Boson 2) = orbitalPlaneIsometry i (-t) (WithLp.toLp 2 y) := by
  have a := plane_row i hi (-t) (WithLp.toLp 2 y)
  rw [neg_neg] at a; rw [← a]
theorem lp_cont : Continuous fun y : Pt => (WithLp.toLp 2 y : Boson 2) := PiLp.continuous_toLp 2 _

theorem gn_Co {P Q : Boson 2 → Fermion 2} (cP : Continuous P) (gQ : Q.HasTemperateGrowth) (hP : Cov P) (hQ : Cov Q) (kP : GC P) (kQ : GC Q) : Co (gn P Q) where
  cont e := (gn_cont e cP gQ).comp lp_cont
  row i hi t x v := by
    unfold gn; rw [pr_gn, pr_gn, row_iso i hi, row_iso i hi]
    exact gn_turn gQ (Up i (-t)) (Up_inner i (-t)) (orbitalPlaneIsometry i (-t)) (hP i hi (-t)) (hQ i hi (-t)) _ _
  col m h x v := by
    have e (y : Pt) : (WithLp.toLp 2 (FCP.CoreShape.ht m y) : Boson 2) = (GD).boson (hg m h) (WithLp.toLp 2 y) := (boson_half h (WithLp.toLp 2 y)).symm
    unfold gn; rw [pr_gn, pr_gn, e, e]
    exact gn_turn gQ (Uh m h) (Uh_inner m h) ((GD).boson (hg m h)) (Uh_field kP m h) (Uh_field kQ m h) _ _

theorem gt_Co {P Q : Boson 2 → Fermion 2} (cP : Continuous P) (cQ : Continuous Q) (hP : Cov P) (hQ : Cov Q) (kP : GC P) (kQ : GC Q) : Co (gt P Q) where
  cont e := (gt_cont Tnn e cP cQ).comp lp_cont
  row i hi t x v := by
    have e : rowRot i 8 t v = (orbitalPlaneIsometry i (-t) (WithLp.toLp 2 v)).ofLp := by rw [← row_iso i hi]
    unfold gt; rw [row_iso i hi, e]
    exact gt_turn_row (T := Tnn) Tn_real (FCP.BFSSFixed52NativeClifford.Tn_adjoint MP) (Up_inner i (-t)) (realSpinPlaneRotation_orthogonal MP i (-t)).2 (theta_cov i (-t)) (gamma_cov i hi (-t))
      (orbitalPlaneIsometry i (-t)) (orbitalPlaneIsometry_apply i (-t)) (hP i hi (-t) _) (hQ i hi (-t) _) (WithLp.toLp 2 x) (WithLp.toLp 2 v)
  col m h x v := by
    have e (y : Pt) : (WithLp.toLp 2 (FCP.CoreShape.ht m y) : Boson 2) = (GD).boson (hg m h) (WithLp.toLp 2 y) := (boson_half h (WithLp.toLp 2 y)).symm
    have e' : FCP.CoreShape.ht m v = ((GD).boson (hg m h) (WithLp.toLp 2 v)).ofLp := by rw [← e]
    unfold gt; rw [e, e']
    exact gt_turn_col (T := Tnn) (FCP.BFSSFixed52NativeClifford.Tn_adjoint MP) (Uh_inner m h) ((GD).boson (hg m h)) (Uh_charge m h) (Uh_field kP m h _) (Uh_field kQ m h _) (WithLp.toLp 2 x) (WithLp.toLp 2 v)

#print axioms gn_Co
#print axioms gt_Co
end
end FCP.PairCov
