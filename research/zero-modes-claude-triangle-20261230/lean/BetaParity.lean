import SectionParity
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD11PairedSmoothCoreAction
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD13KineticGammaContraction

/-! LOCAL CANDIDATE, not qualified. The fourth family: `β` forms of opposite parity vanish.

`bG(P,Q)(x) = Σ_e Re ⟪P, B_e(x) ∂_e Q⟫`, `B_e(x) = Σ_d x_d Σ_s T_{s d} T_{s e} - 16 x_e`. The operators
`T_s(y) = Σ_d y_d T_{s d}` satisfy `U T_s(R y) = Σ_r O_{r s} T_r(y) U` under a plane rotation (`charge_cov`), `O` the
orthogonal spin matrix; so `Σ_s T_s(x) T_s(e)` turns like a scalar and `bG` is invariant (`beta_inv`). Hence
**`beta_parity`**: `bG P_l P_r = 0` at every `x` if `deg l + deg r` is odd, all 16 sections. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.BetaParity
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.SectionParity
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSFixed52ChargeIBP
open scoped InnerProductSpace

/-! ### Any space -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
abbrev Eb := EuclideanSpace ℝ (Fin 9 × Fin 3)

/-- `T_s(y) = Σ_d y_d T_{s d}`. -/
def Ty (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (s : Fin 16) (y : Eb) (w : V) : V := ∑ d, y d • T s d w

theorem Ty_add (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (s) (y y' : Eb) (w : V) : Ty T s (y + y') w = Ty T s y w + Ty T s y' w := by
  unfold Ty; rw [← sum_add_distrib]; exact sum_congr rfl fun d _ => by rw [PiLp.add_apply, add_smul]
theorem Ty_smul (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (s) (r : ℝ) (y : Eb) (w : V) : Ty T s (r • y) w = r • Ty T s y w := by
  unfold Ty; rw [smul_sum]; exact sum_congr rfl fun d _ => by rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
theorem Ty_ed (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (s) (e) (w : V) : Ty T s (ed e) w = T s e w := by
  unfold Ty ed; simp
/-- The map `y ↦ T_s(y) w`. -/
def TyL (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (s : Fin 16) (w : V) : Eb →L[ℝ] V :=
  LinearMap.toContinuousLinearMap ⟨⟨fun y => Ty T s y w, fun y y' => Ty_add T s y y' w⟩, fun r y => Ty_smul T s r y w⟩
theorem TyL_apply (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (s) (w : V) (y : Eb) : TyL T s w y = Ty T s y w := rfl

/-- The charge operators built from `θ` and `γ`. -/
def Tg (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (s : Fin 16) (d : Fin 9 × Fin 3) (w : V) : V :=
  (Real.sqrt 2) • ∑ b, γ d.1 s b • θ b d.2 w

theorem collect (F : Fin 9 → Fin 3 → Fin 16 → ℝ) (u : Fin 16 → Fin 3 → V) :
    ∑ d : Fin 9 × Fin 3, ∑ a, F d.1 d.2 a • u a d.2 = ∑ C, ∑ a, (∑ k, F k C a) • u a C := by
  rw [Fintype.sum_prod_type_right]; refine sum_congr rfl fun C _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun a _ => by rw [sum_smul]

/-- **Covariance of the charge operators.** -/
theorem charge_cov {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V}
    (hT : ∀ s d w, T s d w = Tg γ θ s d w) {U : V →L[ℂ] V} {O : Matrix (Fin 16) (Fin 16) ℝ} {S : Matrix (Fin 9) (Fin 9) ℝ}
    (hU : ∀ b B w, U (θ b B w) = ∑ a, O a b • θ a B (U w)) (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose))
    {R : Eb → Eb} (hR : ∀ x k C, R x (k, C) = ∑ l, S l k * x (l, C)) (s : Fin 16) (x : Eb) (w : V) :
    U (Ty T s (R x) w) = ∑ r, O r s • Ty T r x (U w) := by
  have g (l : Fin 9) (a : Fin 16) : ∑ k, S l k * ∑ b, γ k s b * O a b = ∑ r, O r s * γ l r a := by
    have := congrFun (congrFun (hγ l) s) a
    rw [Matrix.mul_apply, Matrix.sum_apply] at this
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul] at this
    exact this.symm
  have A (d : Fin 9 × Fin 3) : U (T s d w) = ∑ a, (Real.sqrt 2 * ∑ b, γ d.1 s b * O a b) • θ a d.2 (U w) := by
    rw [hT, Tg, clm_real, map_sum]
    simp only [clm_real, hU, smul_sum, smul_smul]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [← sum_smul]; congr 1; rw [mul_sum]
  have L : U (Ty T s (R x) w) = ∑ d : Fin 9 × Fin 3, ∑ a, (R x (d.1, d.2) * (Real.sqrt 2 * ∑ b, γ d.1 s b * O a b)) • θ a d.2 (U w) := by
    unfold Ty; rw [map_sum]; refine sum_congr rfl fun d _ => ?_
    rw [clm_real, A, smul_sum]; exact sum_congr rfl fun a _ => smul_smul _ _ _
  have M : ∑ r, O r s • Ty T r x (U w) = ∑ d : Fin 9 × Fin 3, ∑ a, (x (d.1, d.2) * (Real.sqrt 2 * ∑ r, O r s * γ d.1 r a)) • θ a d.2 (U w) := by
    unfold Ty; simp only [smul_sum]; rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
    simp only [hT, Tg, smul_sum, smul_smul]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [← sum_smul]; congr 1; simp only [mul_sum]; exact sum_congr rfl fun r _ => by ring
  rw [L, M, collect (fun k C a => R x (k, C) * (Real.sqrt 2 * ∑ b, γ k s b * O a b)) (fun a C => θ a C (U w)),
    collect (fun k C a => x (k, C) * (Real.sqrt 2 * ∑ r, O r s * γ k r a)) (fun a C => θ a C (U w))]
  refine sum_congr rfl fun C _ => sum_congr rfl fun a _ => ?_
  congr 1
  simp only [hR, ← g, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
  simp only [mul_sum]; exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => by ring

theorem rp_sub_right (a b c : V) : rp a (b - c) = rp a b - rp a c := by unfold rp; rw [inner_sub_right, map_sub]

/-- `β` as a trace. -/
theorem gB_trace {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) (P Q : Eb → V) (x : Eb) :
    gB T P Q x = ∑ s, ∑ e, rp (Ty T s (ed e) (Ty T s x (P x))) (fderiv ℝ Q x (ed e)) - 16 * rp (P x) (fderiv ℝ Q x x) := by
  have sa (s d) (a b : V) : rp a (T s d b) = rp (T s d a) b := by
    unfold rp; conv_lhs => rw [← ha s d]
    rw [ContinuousLinearMap.adjoint_inner_right]
  have xs : fderiv ℝ Q x x = ∑ e, x e • fderiv ℝ Q x (ed e) := by
    have : x = ∑ e, x e • ed e := by ext i; simp [ed, Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [show fderiv ℝ Q x x = fderiv ℝ Q x (∑ e, x e • ed e) from congrArg _ this, map_sum]
    exact sum_congr rfl fun e _ => map_smul _ _ _
  have b (e) : rp (P x) (Bt T x e (dP Q e x)) = ∑ s, rp (Ty T s (ed e) (Ty T s x (P x))) (fderiv ℝ Q x (ed e)) - 16 * (x e * rp (P x) (fderiv ℝ Q x (ed e))) := by
    unfold Bt dP
    have h1 : ((∑ d, (x d : ℂ) • Aop T d e) - ((16 * x e : ℝ) : ℂ) • (1 : V →L[ℂ] V)) (fderiv ℝ Q x (ed e)) = ∑ d, x d • ∑ s, T s d (T s e (fderiv ℝ Q x (ed e))) - (16 * x e) • fderiv ℝ Q x (ed e) := by
      rw [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, Complex.coe_smul]
      congr 1
      refine sum_congr rfl fun d _ => ?_
      rw [_root_.smul_apply, Complex.coe_smul]; unfold Aop; rw [_root_.sum_apply]
      exact congrArg _ (sum_congr rfl fun s _ => by rw [ha]; rfl)
    rw [h1, rp_sub_right, rp_smul_right, rp_sum_r]
    have h2 (s) : rp (Ty T s (ed e) (Ty T s x (P x))) (fderiv ℝ Q x (ed e)) = ∑ d, x d * rp (P x) (T s d (T s e (fderiv ℝ Q x (ed e)))) := by
      rw [Ty_ed, ← sa]; unfold Ty; rw [rp_sum_l]
      exact sum_congr rfl fun d _ => by rw [rp_smul_left, sa s d (P x)]
    simp only [h2, rp_smul_right, rp_sum_r, mul_sum]
    rw [sum_comm]; ring
  unfold gB
  rw [sum_congr rfl fun e _ => b e, sum_sub_distrib, sum_comm, xs, rp_sum_r, mul_sum]
  simp only [rp_smul_right]

/-- **Invariance of `β`** under an isometry with a covariant unitary. -/
theorem gB_inv {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V}
    (hT : ∀ s d w, T s d w = Tg γ θ s d w) (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) {U : V →L[ℂ] V} (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ)
    {O : Matrix (Fin 16) (Fin 16) ℝ} (hO : O * O.transpose = 1) {S : Matrix (Fin 9) (Fin 9) ℝ}
    (hU : ∀ b B w, U (θ b B w) = ∑ a, O a b • θ a B (U w)) (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose))
    (R : Eb ≃ₗᵢ[ℝ] Eb) (hR : ∀ x k C, R x (k, C) = ∑ l, S l k * x (l, C)) {P Q : Eb → V} (gQ : Q.HasTemperateGrowth)
    (hP : ∀ x, U (P (R x)) = P x) (hQ : ∀ x, U (Q (R x)) = Q x) (x : Eb) : gB T P Q (R x) = gB T P Q x := by
  have c := charge_cov hT hU hγ (R := R) hR
  have o (r r' : Fin 16) : ∑ s, O r s * O r' s = if r = r' then 1 else 0 := by
    have := congrFun (congrFun hO r) r'
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  rw [gB_trace ha, gB_trace ha]
  congr 1
  · have t (s) : ∑ e, rp (Ty T s (ed e) (Ty T s (R x) (P (R x)))) (fderiv ℝ Q (R x) (ed e)) =
        ∑ e, ∑ r, ∑ r', O r s * O r' s * rp (Ty T r (ed e) (Ty T r' x (P x))) (fderiv ℝ Q x (ed e)) := by
      refine (trace_iso (TyL T s (Ty T s (R x) (P (R x)))) (fderiv ℝ Q (R x)) R).symm.trans ?_
      refine sum_congr rfl fun e _ => ?_
      rw [← rp_unitary U iU, dP_cov gQ U R hQ, TyL_apply, c, c, hP, rp_sum_l]
      refine sum_congr rfl fun r _ => ?_
      have l : Ty T r (ed e) (∑ r', O r' s • Ty T r' x (P x)) = ∑ r', O r' s • Ty T r (ed e) (Ty T r' x (P x)) := by
        rw [Ty_ed, map_sum]; exact sum_congr rfl fun r' _ => by rw [clm_real, Ty_ed]
      rw [l, rp_smul_left, rp_sum_l, mul_sum]
      exact sum_congr rfl fun r' _ => by rw [rp_smul_left]; ring
    simp only [t]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, o, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  · rw [← rp_unitary U iU, hP, dP_cov gQ U R hQ]

/-- `β` at the opposite point. -/
theorem gB_neg (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) {P Q : Eb → V} (gQ : Q.HasTemperateGrowth) {a b : ℝ} (hP : ∀ x, P (-x) = a • P x) (hQ : ∀ x, Q (-x) = b • Q x) (x : Eb) :
    gB T P Q (-x) = a * b * gB T P Q x := by
  unfold gB; rw [mul_sum]; refine sum_congr rfl fun e _ => ?_
  have n : Bt T (-x) e = -Bt T x e := by
    unfold Bt; rw [neg_sub', ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun d _ => by rw [PiLp.neg_apply, Complex.ofReal_neg, neg_smul]
    · rw [PiLp.neg_apply, mul_neg, Complex.ofReal_neg, neg_smul]
  rw [dP_neg gQ hQ, n, hP, _root_.neg_apply, clm_real, rp_neg_right, rp_smul_left, rp_smul_right]; ring
end Generic

/-! ### The literal case -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

open private plane_theta_intertwining from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD11PairedSmoothCoreAction in
theorem theta_cov (i : Fin 9) (t : ℝ) (b : Fin 16) (B : Fin 3) (w : Fermion 2) :
    Up i t ((MP).theta b B w) = ∑ a, realSpinPlaneRotation MP i t a b • (MP).theta a B (Up i t w) := by
  have h := congrArg (fun A : Fermion 2 →L[ℂ] Fermion 2 => A w) (plane_theta_intertwining i t b B)
  have e : (∑ a : SpinIndex, NormedSpace.exp (FCP.BFSSP3AuxHardyG18HBD3.spinPlaneCoefficient MP i t) a b • (MP).theta a B) (Up i t w) = ∑ a, realSpinPlaneRotation MP i t a b • (MP).theta a B (Up i t w) := by
    rw [_root_.sum_apply]; refine sum_congr rfl fun a _ => ?_
    rw [← realSpinPlaneRotation_map, _root_.smul_apply, Matrix.map_apply, Complex.coe_smul]
  exact h.trans e

theorem gamma_cov (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (l : Fin 9) :
    (realSpinPlaneRotation MP i t).transpose * (MP).gamma l = ∑ k, realSpatialPlaneRotation i t l k • ((MP).gamma k * (realSpinPlaneRotation MP i t).transpose) := by
  have h := FCP.BFSSP3AuxHardyG18HBD13.kinetic_gamma_contraction MP i hi t l
  ext a b
  have k := congrFun (congrFun h a) b
  rw [sum_mul, Matrix.sum_apply] at k
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul] at k ⊢
  apply Complex.ofReal_injective
  push_cast
  refine k.trans (sum_congr rfl fun c _ => ?_)
  rw [mul_sum]; exact sum_congr rfl fun j _ => mul_assoc _ _ _

theorem Tn_real (s : Fin 16) (d : Fin 9 × Fin 3) (w : Fermion 2) : FCP.BFSSFixed52NativeClifford.Tn MP s d w = Tg (MP).gamma (MP).theta s d w := by
  unfold FCP.BFSSFixed52NativeClifford.Tn Tg
  rw [_root_.smul_apply, _root_.sum_apply, Complex.coe_smul]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  rw [_root_.smul_apply, Complex.coe_smul]; rfl

theorem beta_inv {P Q : Boson 2 → Fermion 2} (gQ : Q.HasTemperateGrowth) (hP : Cov P) (hQ : Cov Q) (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) :
    bG MP P Q (orbitalPlaneIsometry i t x) = bG MP P Q x :=
  gB_inv (T := FCP.BFSSFixed52NativeClifford.Tn MP) Tn_real (FCP.BFSSFixed52NativeClifford.Tn_adjoint MP) (Up_inner i t) (realSpinPlaneRotation_orthogonal MP i t).2 (theta_cov i t) (gamma_cov i hi t)
    (orbitalPlaneIsometry i t) (orbitalPlaneIsometry_apply i t) gQ (hP i hi t) (hQ i hi t) x

/-- **`β` forms of opposite parity vanish**, all sections. -/
theorem beta_parity {l r : ℕ × ℕ} (h : ¬ Even (l.2 + r.2)) (x : Boson 2) : bG MP (sec MP s₀ l) (sec MP s₀ r) x = 0 := by
  have a := even_form (beta_inv (sec_growth MP s₀ r) (secE_zero l ▸ secE_cov 0 l) (secE_zero r ▸ secE_cov 0 r)) x
  have b : bG MP (sec MP s₀ l) (sec MP s₀ r) (-x) = _ := gB_neg (FCP.BFSSFixed52NativeClifford.Tn MP) (sec_growth MP s₀ r) (sec_neg l) (sec_neg r) x
  rw [sign_odd h, neg_one_mul] at b
  have c : bG MP (sec MP s₀ l) (sec MP s₀ r) (-x) = -bG MP (sec MP s₀ l) (sec MP s₀ r) x := b
  linarith

#print axioms charge_cov
#print axioms beta_parity

end
end FCP.BetaParity
