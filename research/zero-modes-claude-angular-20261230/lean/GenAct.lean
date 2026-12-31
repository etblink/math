import ConsumerNT
import WardDiag

/-! LOCAL CANDIDATE, not qualified. The original generators act on the fields and on their derivatives.

`Rl T P M N`: at every point the derivative of `P` along the linear vector field `M x` is the bilinear `D N` applied to `P x`.
**`rl_bracket`**: such relations are closed under commutators (symmetry of the second derivative). **`rl_fix`**: where `M σ = 0`, the derivatives
transform by `dP(M v) = D N (dP v)`. **`core_row`**, **`core_col`**: the relations hold for the trial cores, all 36 row planes and all colour planes,
from the original spin and gauge actions. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.GenAct
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin FCP.CarBilinear FCP.PairCov
open FCP.SectionParity (Up Cov plane_row core_cov)
open FCP.DiagonalForm (Pt rowRot)
open FCP.BFSSP3AuxHardyG18HBD8 (orbitalPlaneIsometry)

abbrev Es := EuclideanSpace ℝ (Fin 9 × Fin 3)

section Calc
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Derivative of a relation. -/
theorem rel_diff {P : E → V} (hP : ContDiff ℝ 2 P) {A : E →L[ℝ] E} {a : V →L[ℝ] V} (h : ∀ x, fderiv ℝ P x (A x) = a (P x)) (x v : E) :
    fderiv ℝ (fderiv ℝ P) x v (A x) + fderiv ℝ P x (A v) = a (fderiv ℝ P x v) := by
  have d1 : Differentiable ℝ (fderiv ℝ P) := (hP.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have d0 : Differentiable ℝ P := hP.differentiable (by norm_num)
  have e1 := (d1 x).hasFDerivAt.clm_apply (A.hasFDerivAt (x := x))
  have e2 := a.hasFDerivAt.comp x (d0 x).hasFDerivAt
  have e : (fun x => fderiv ℝ P x (A x)) = a ∘ P := funext h
  rw [← e] at e2
  have u := congrArg (fun L => L v) (e1.unique e2)
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at u
  rw [add_comm]; exact u
theorem rel_bracket {P : E → V} (hP : ContDiff ℝ 2 P) {A B : E →L[ℝ] E} {a b : V →L[ℝ] V} (hA : ∀ x, fderiv ℝ P x (A x) = a (P x)) (hB : ∀ x, fderiv ℝ P x (B x) = b (P x)) (x : E) :
    fderiv ℝ P x (A (B x) - B (A x)) = a (b (P x)) - b (a (P x)) := by
  have s : IsSymmSndFDerivAt ℝ P x := hP.contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 := rel_diff hP hA x (B x)
  have h2 := rel_diff hP hB x (A x)
  rw [hB] at h1; rw [hA] at h2
  rw [map_sub, ← h1, ← h2, s (B x) (A x)]; abel
theorem rel_fix {P : E → V} (hP : ContDiff ℝ 2 P) {A : E →L[ℝ] E} {a : V →L[ℝ] V} (h : ∀ x, fderiv ℝ P x (A x) = a (P x)) {σ : E} (z : A σ = 0) (v : E) :
    fderiv ℝ P σ (A v) = a (fderiv ℝ P σ v) := by
  have k := rel_diff hP h σ v
  rw [z, map_zero, zero_add] at k; exact k
end Calc

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- The bilinear as an operator. -/
def DN (T : Idx → V →L[ℂ] V) (N : Matrix Idx Idx ℂ) : V →L[ℂ] V := ∑ x, ∑ y, N x y • (T x ∘L T y)
theorem DN_apply (T : Idx → V →L[ℂ] V) (N) (w : V) : DN T N w = Dv T N w := by
  unfold DN Dv; rw [_root_.sum_apply]; refine sum_congr rfl fun x _ => ?_
  rw [_root_.sum_apply]; rfl
theorem DN_lin (T : Idx → V →L[ℂ] V) (N) (w : V) : DN T N w = D (lin T) N w := by rw [DN_apply, D_lin]; rfl
theorem DN_smul (T : Idx → V →L[ℂ] V) (c : ℂ) (N) (w : V) : DN T (c • N) w = c • DN T N w := by rw [DN_lin, DN_lin, D_smul]; rfl
theorem DN_sub (T : Idx → V →L[ℂ] V) (N N') (w : V) : DN T (N - N') w = DN T N w - DN T N' w := by rw [DN_lin, DN_lin, DN_lin, D_sub]; rfl
theorem D_comm {W : Type*} [AddCommGroup W] [Module ℂ W] {θ : Idx → Module.End ℂ W} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) {M N : Matrix Idx Idx ℂ} (hM : M.transpose = -M) (hN : N.transpose = -N) (w : W) :
    D θ M (D θ N w) - D θ N (D θ M w) = (2 : ℂ) • D θ (M * N - N * M) w := by
  have h := bracket car hM hN
  have k := LinearMap.congr_fun h w
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply] at k; exact k
theorem DN_comm {T : Idx → V →L[ℂ] V} (hT : Maj T) {M N : Matrix Idx Idx ℂ} (hM : M.transpose = -M) (hN : N.transpose = -N) (w : V) :
    DN T M (DN T N w) - DN T N (DN T M w) = (2 : ℂ) • DN T (M * N - N * M) w := by
  have k := D_comm (W := V) (θ := lin T) (car_lin hT.car) hM hN w
  rw [← DN_lin, ← DN_lin, ← DN_lin, ← DN_lin, ← DN_lin] at k; exact k
/-- The same operator, real scalars. -/
def DR (T : Idx → V →L[ℂ] V) (N : Matrix Idx Idx ℂ) : V →L[ℝ] V := (DN T N).restrictScalars ℝ
theorem DR_apply (T : Idx → V →L[ℂ] V) (N) (w : V) : DR T N w = DN T N w := rfl
/-- Relation between a linear vector field and a bilinear. -/
def Rl (T : Idx → V →L[ℂ] V) (P : Es → V) (M : Es →L[ℝ] Es) (N : Matrix Idx Idx ℂ) : Prop := ∀ x, fderiv ℝ P x (M x) = DN T N (P x)
theorem two_diff {P : Es → V} (hP : P.HasTemperateGrowth) : ContDiff ℝ 2 P := hP.1.of_le (by simp)
theorem rl_bracket {T : Idx → V →L[ℂ] V} (hT : Maj T) {P : Es → V} (hP : P.HasTemperateGrowth) {A B : Es →L[ℝ] Es} {M N : Matrix Idx Idx ℂ} (hM : M.transpose = -M) (hN : N.transpose = -N)
    (hA : Rl T P A M) (hB : Rl T P B N) (x : Es) : fderiv ℝ P x (A (B x) - B (A x)) = (2 : ℂ) • DN T (M * N - N * M) (P x) := by
  have d := DN_comm hT hM hN (P x)
  rw [← d]
  have k : fderiv ℝ P x (A (B x) - B (A x)) = DR T M (DR T N (P x)) - DR T N (DR T M (P x)) := rel_bracket (two_diff hP) (a := DR T M) (b := DR T N) (fun x => (hA x).trans (DR_apply T M _).symm) (fun x => (hB x).trans (DR_apply T N _).symm) x
  rw [DR_apply, DR_apply, DR_apply, DR_apply] at k; exact k
/-- **Derivatives at a fixed point.** -/
theorem rl_fix {T : Idx → V →L[ℂ] V} {P : Es → V} (hP : P.HasTemperateGrowth) {M : Es →L[ℝ] Es} {N : Matrix Idx Idx ℂ} (h : Rl T P M N) {σ : Es} (z : M σ = 0) (v : Es) :
    fderiv ℝ P σ (M v) = DN T N (fderiv ℝ P σ v) := by
  have k : fderiv ℝ P σ (M v) = DR T N (fderiv ℝ P σ v) := rel_fix (two_diff hP) (a := DR T N) (fun x => (h x).trans (DR_apply T N _).symm) z v
  rw [DR_apply] at k; exact k
theorem rl_zero {T : Idx → V →L[ℂ] V} {P : Es → V} {M : Es →L[ℝ] Es} {N : Matrix Idx Idx ℂ} (h : Rl T P M N) {σ : Es} (z : M σ = 0) : DN T N (P σ) = 0 := by
  rw [← h, z, map_zero]
end Generic

/-! ### Rotations -/
def rowF (i j : Fin 9) (x : Pt) : Pt := fun p => (if p.1 = i then x (j, p.2) else 0) - if p.1 = j then x (i, p.2) else 0
def colF (c d : Fin 3) (x : Pt) : Pt := fun p => (if p.2 = c then x (p.1, d) else 0) - if p.2 = d then x (p.1, c) else 0
/-- A linear map from its coordinates. -/
def mkL (F : Pt →ₗ[ℝ] Pt) : Es →L[ℝ] Es := LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ Pt).symm.toLinearMap ∘ₗ F ∘ₗ (WithLp.linearEquiv 2 ℝ Pt).toLinearMap)
def rowM (i j : Fin 9) : Es →L[ℝ] Es := mkL
  { toFun := rowF i j
    map_add' := fun x y => by funext p; unfold rowF; simp only [Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun r x => by funext p; unfold rowF; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
def colM (c d : Fin 3) : Es →L[ℝ] Es := mkL
  { toFun := colF c d
    map_add' := fun x y => by funext p; unfold colF; simp only [Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun r x => by funext p; unfold colF; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
theorem rowM_apply (i j) (x : Es) (p) : rowM i j x p = rowF i j x.ofLp p := rfl
theorem colM_apply (c d) (x : Es) (p) : colM c d x p = colF c d x.ofLp p := rfl
/-- The matrices of the generators. -/
def Nr (i j : Fin 9) : Matrix Idx Idx ℂ := (1 / 4 : ℂ) • Ms i j
open scoped Kronecker in
def Nc (c d : Fin 3) : Matrix Idx Idx ℂ := (1 / 2 : ℂ) • ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ (u c d - u d c))
theorem Nr_skew {i j : Fin 9} (h : i ≠ j) : (Nr i j).transpose = -Nr i j := by unfold Nr; rw [Matrix.transpose_smul, Ms_skew h, smul_neg]
theorem u_T (c d : Fin 3) : (u c d).transpose = u d c := by ext a b; change (if c = b ∧ d = a then (1 : ℂ) else 0) = if d = a ∧ c = b then 1 else 0; simp only [and_comm]
theorem Nc_skew (c d : Fin 3) : (Nc c d).transpose = -Nc c d := by
  unfold Nc; rw [Matrix.transpose_smul, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.transpose_sub, u_T, u_T, ← smul_neg]
  congr 1; ext x y; simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.sub_apply]; ring

theorem Ms_br {i j k : Fin 9} (ik : i ≠ k) (jk : j ≠ k) (ij : i ≠ j) : Ms i k * Ms j k - Ms j k * Ms i k = (-2 : ℂ) • Ms i j := by
  have e : G i * G k * (G j * G k) - G j * G k * (G i * G k) = (-2 : ℂ) • (G i * G j) := by
    have a : ∀ a b : Fin 9, b ≠ k → G a * G k * (G b * G k) = -(G a * G b) := fun a b h => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G k), G_anti h.symm, Matrix.neg_mul, Matrix.mul_assoc, G_sq, Matrix.mul_one, Matrix.mul_neg]
    rw [a i j jk, a j i ik, G_anti ij.symm]; module
  unfold Ms
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.smul_kronecker, ← e]
  ext x y; simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]; ring

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- All row planes from the planes `(i,8)`. -/
theorem row_all {T : Idx → V →L[ℂ] V} (hT : Maj T) {P : Es → V} (hP : P.HasTemperateGrowth) (h : ∀ i, i ≠ 8 → Rl T P (rowM i 8) (Nr i 8)) {i j : Fin 9} (ij : i ≠ j) : Rl T P (rowM i j) (Nr i j) := by
  by_cases hj : j = 8
  · subst hj; exact h i ij
  by_cases hi : i = 8
  · subst hi; intro x
    have := h j hj x
    have e : rowM 8 j x = -rowM j 8 x := by ext p; change rowF 8 j x.ofLp p = -rowF j 8 x.ofLp p; unfold rowF; ring
    have n : Nr 8 j = (-1 : ℂ) • Nr j 8 := by
      unfold Nr Ms; rw [G_anti (Ne.symm hj), smul_comm]; congr 1; ext x y; simp [Matrix.kroneckerMap_apply]
    rw [e, map_neg, this, n, DN_smul, neg_one_smul]
  intro x
  have b := rl_bracket hT hP (Nr_skew hi) (Nr_skew hj) (h i hi) (h j hj) x
  have e : rowM i 8 (rowM j 8 x) - rowM j 8 (rowM i 8 x) = -rowM i j x := by
    ext ⟨k, C⟩
    change rowF i 8 (rowF j 8 x.ofLp) (k, C) - rowF j 8 (rowF i 8 x.ofLp) (k, C) = -rowF i j x.ofLp (k, C)
    unfold rowF; dsimp only
    by_cases a : k = i
    · subst a; simp [hi, ij, Ne.symm hj]
    · by_cases b : k = j
      · subst b; simp [hj, Ne.symm ij, Ne.symm hi]
      · by_cases c : k = 8
        · subst c; simp [hi, hj, Ne.symm hi, Ne.symm hj, ij, Ne.symm ij]
        · simp [a, b, c]
  have m : Nr i 8 * Nr j 8 - Nr j 8 * Nr i 8 = (-1 / 2 : ℂ) • Nr i j := by
    unfold Nr; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_sub, Ms_br hi hj ij, smul_smul, smul_smul, smul_smul]; congr 1; norm_num
  rw [e, m, map_neg, DN_smul, smul_smul, show (2 : ℂ) * (-1 / 2) = -1 by norm_num, neg_one_smul, neg_inj] at b
  exact b
end Generic

/-! ### The trial cores -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

theorem fd_gr {P : Boson 2 → Fermion 2} (hP : P.HasTemperateGrowth) (x : Boson 2) : HasFDerivAt P (fderiv ℝ P x) x := (hP.1.differentiable (by simp) x).hasFDerivAt

section CurveGen
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
/-- An exponential that undoes a curve. -/
theorem exp_curve {K : V →L[ℂ] V} {y : ℝ → V} {y' : V} (hy : HasDerivAt y y' 0) (h : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • K) (y t) = y 0) : y' = -K (y 0) := by
  have e : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • K)) K 0 := by
    have a := hasDerivAt_exp_smul_const (𝕂 := ℂ) K (0 : ℂ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at a
    have q : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      have := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)); rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at this; exact this
    rw [← Complex.ofReal_zero] at a
    have b := HasDerivAt.scomp (0 : ℝ) (g₁ := fun u : ℂ => NormedSpace.exp (u • K)) (h := fun t : ℝ => (t : ℂ)) a q
    rw [one_smul] at b; exact b
  have e := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e
  have c := e.clm_apply hy
  have k := c.unique ((hasDerivAt_const (0 : ℝ) (y 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  have k' : K (y 0) + NormedSpace.exp (((0 : ℝ) : ℂ) • K) y' = 0 := k
  rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero] at k'
  exact eq_neg_of_add_eq_zero_right k'
theorem exp_field {K : V →L[ℂ] V} {P : Es → V} {c : ℝ → Es} {c' x : Es} (hP : DifferentiableAt ℝ P x) (h0 : c 0 = x) (hc : HasDerivAt c (-c') 0)
    (h : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • K) (P (c t)) = P x) : fderiv ℝ P x c' = K (P x) := by
  subst h0
  have y : HasDerivAt (P ∘ c) (fderiv ℝ P (c 0) (-c')) 0 := hP.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have k := exp_curve y h
  rw [map_neg, neg_inj] at k; exact k
end CurveGen

theorem row_curve {i : Fin 9} (hi : i ≠ 8) (x : Boson 2) : HasDerivAt (fun t : ℝ => orbitalPlaneIsometry i t x) (-rowM i 8 x) 0 := by
  have c0 := Real.hasDerivAt_cos 0
  have s0 := Real.hasDerivAt_sin 0
  rw [Real.sin_zero, neg_zero] at c0; rw [Real.cos_zero] at s0
  have hc : HasDerivAt (fun t : ℝ => Real.cos (-t)) 0 0 := by simpa using c0
  have hs : HasDerivAt (fun t : ℝ => Real.sin (-t)) (-1) 0 := by
    have e : (fun t : ℝ => Real.sin (-t)) = -Real.sin := funext fun t => Real.sin_neg t
    rw [e]; exact s0.neg
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ]
  apply (hasFDerivWithinAt_piLp (p := 2)).mpr
  intro p
  have h : HasDerivAt (fun t : ℝ => rowRot i 8 (-t) x.ofLp p) (-rowF i 8 x.ofLp p) 0 := by
    obtain ⟨k, C⟩ := p
    unfold rowRot rowF; dsimp only
    by_cases a : k = i
    · subst a; simp only [ite_true, ite_eq_right hi, sub_zero]
      have := (hc.mul_const (x.ofLp (k, C))).add (hs.mul_const (x.ofLp (8, C)))
      convert this using 1; ring
    · by_cases b : k = 8
      · subst b; simp only [ite_eq_right a, ite_true, zero_sub, neg_neg]
        have := (hs.neg.mul_const (x.ofLp (i, C))).add (hc.mul_const (x.ofLp (8, C)))
        convert this using 1; ring
      · simp only [ite_eq_right a, ite_eq_right b, sub_zero, neg_zero]; exact hasDerivAt_const _ _
  have e : (fun t : ℝ => orbitalPlaneIsometry i t x p) = fun t => rowRot i 8 (-t) x.ofLp p := funext fun t => congrFun (plane_row i hi t x) p
  rw [← e] at h
  have g := h.hasFDerivAt.hasFDerivWithinAt (s := Set.univ)
  refine g.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_toSpanSingleton]; rfl

theorem row_iso0 {i : Fin 9} (hi : i ≠ 8) (x : Boson 2) : orbitalPlaneIsometry i 0 x = x := by
  have a := plane_row i hi 0 x
  have : (orbitalPlaneIsometry i 0 x).ofLp = x.ofLp := by
    rw [a]; funext p; unfold rowRot; simp only [neg_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, zero_add]
    split_ifs with h1 h2
    · rw [← h1]
    · rw [← h2]
    · rfl
  exact (WithLp.ofLp_injective 2) this
theorem field_rowK {P : Boson 2 → Fermion 2} (gP : P.HasTemperateGrowth) (hP : Cov P) (i : Fin 9) (hi : i ≠ 8) (x : Boson 2) :
    fderiv ℝ P x (rowM i 8 x) = FCP.BFSSP3AuxHardyG18G.planeK MP i (P x) := by
  exact exp_field (K := FCP.BFSSP3AuxHardyG18G.planeK MP i) (fd_gr gP x).differentiableAt (row_iso0 hi x) (row_curve hi x) (hP i hi · x)
theorem planeK_DN {i : Fin 9} (hi : i ≠ 8) (w : Fermion 2) : FCP.BFSSP3AuxHardyG18G.planeK MP i w = DN th (Nr i 8) w := by
  rw [plane_literal hi, Sv_eq th hi, smul_smul]
  unfold Nr; rw [DN_smul, DN_apply]
  refine congrArg (· • _) ?_; linear_combination (-1 / 4 : ℂ) * Complex.I_mul_I
theorem field_row {P : Boson 2 → Fermion 2} (gP : P.HasTemperateGrowth) (hP : Cov P) (i : Fin 9) (hi : i ≠ 8) : Rl th P (rowM i 8) (Nr i 8) := by
  intro x; rw [← planeK_DN hi]; exact field_rowK gP hP i hi x

theorem eps_u : ∀ c d : Fin 3, c ≠ d → ∃ (a : Fin 3) (b : Bool), ∀ x y, ((if c = x ∧ d = y then 1 else 0) - (if d = x ∧ c = y then 1 else 0) : ℤ) = (if b then 1 else -1) * eps a x y := by decide
theorem field_col {P : Boson 2 → Fermion 2} (gP : P.HasTemperateGrowth) (hP : GC P) {c d : Fin 3} (cd : c ≠ d) : Rl th P (colM c d) (Nc c d) := fun x => by
  obtain ⟨a, b, hu⟩ := eps_u c d cd
  generalize (if b then (1 : ℤ) else -1) = s at hu
  have b0 : (GD).boson (FCP.BFSSSU2PhysicalDomainL6G6X.sourcePlusIGaugeCurve a 0) x = x := by
    rw [FCP.BFSSSU2PhysicalDomainL6G6X.sourcePlusIGaugeCurve_one, map_one]; rfl
  have y := (fd_gr gP ((GD).boson (FCP.BFSSSU2PhysicalDomainL6G6X.sourcePlusIGaugeCurve a 0) x)).comp_hasDerivAt (0 : ℝ) (FCP.BFSSSU2PhysicalDomainL6G7N.actualBosonGauge_vector_derivative_zero a x)
  rw [b0] at y
  have f := FCP.BFSSSU2PhysicalDomainL6G7L.actualGaugeFermion_derivative_zero a (P x)
  have e : (P ∘ fun t : ℝ => FCP.BFSSSU2GaugeG2A.bosonGauge (FCP.BFSSSU2PhysicalDomainL6G6X.sourcePlusIGaugeCurve a t) x) = fun t => FCP.BFSSSU2GaugeG4B.fermionGaugeLinearEquiv (FCP.BFSSSU2PhysicalDomainL6G6X.sourcePlusIGaugeCurve a t) (P x) := funext fun t => hP _ x
  rw [← e] at f
  have k : fderiv ℝ P x (FCP.BFSSSU2PhysicalDomainL6G7N.sourceBosonGaugeTangent a x) = FCP.BFSSSU2PhysicalDomainL6G6K.sourceFiberFermionColorGenerator MP a (P x) := y.unique f
  have r : Real.sqrt 2 ≠ 0 := by positivity
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have t : colM c d x = ((s : ℝ) / Real.sqrt 2) • FCP.BFSSSU2PhysicalDomainL6G7N.sourceBosonGaugeTangent a x := by
    ext ⟨i, q⟩
    rw [PiLp.smul_apply, FCP.BFSSSU2PhysicalDomainL6G7N.sourceBosonGaugeTangent_apply, smul_eq_mul]
    simp only [FCP.FrozenSource.paired_structureConstant, eps_literal]
    have cy : ∀ q A a : Fin 3, eps q A a = eps a q A := by decide
    have v (A : Fin 3) : ((if c = q ∧ d = A then 1 else 0 : ℤ) : ℝ) - ((if d = q ∧ c = A then 1 else 0 : ℤ) : ℝ) = (s : ℝ) * (eps a q A : ℝ) := by exact_mod_cast hu q A
    change (if q = c then x (i, d) else 0) - (if q = d then x (i, c) else 0) = _
    have e : (if q = c then x (i, d) else 0) - (if q = d then x (i, c) else 0) = ∑ A, (((if c = q ∧ d = A then 1 else 0 : ℤ) : ℝ) - ((if d = q ∧ c = A then 1 else 0 : ℤ) : ℝ)) * x (i, A) := by
      simp only [sub_mul, sum_sub_distrib]
      refine congrArg₂ _ ?_ ?_
      · by_cases h : q = c
        · subst h; simp
        · simp [h, Ne.symm h]
      · by_cases h : q = d
        · subst h; simp
        · simp [h, Ne.symm h]
    rw [e, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [v, ← cy q A a]; field_simp
  rw [t, map_smul, k, colour_literal, Cv_eq]
  have n : Nc c d = ((s : ℂ) / 2) • Mc a := by
    ext ⟨α, b⟩ ⟨β, b'⟩
    have w : ((if c = b ∧ d = b' then 1 else 0 : ℤ) : ℂ) - ((if d = b ∧ c = b' then 1 else 0 : ℤ) : ℂ) = (s : ℂ) * (eps a b b' : ℂ) := by exact_mod_cast hu b b'
    unfold Nc Mc; simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, smul_eq_mul]
    unfold u E; push_cast at w; rw [w]; ring
  rw [n, DN_smul, DN_apply, ← Complex.coe_smul, smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  have r' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r
  have r2' : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast r2
  push_cast; field_simp
  linear_combination (-2 * (s : ℂ)) * Complex.I_mul_I - (s : ℂ) * r2'

/-- **Relations of the trial cores.** -/
theorem core_row (f : Family) (p : ℕ) {i j : Fin 9} (ij : i ≠ j) : Rl th (originalTrialCore MP s₀ f p) (rowM i j) (Nr i j) :=
  row_all maj₀ (FCP.WardDiag.cr_growth (f, p)) (field_row (FCP.WardDiag.cr_growth (f, p)) (core_cov f p)) ij
theorem core_col (f : Family) (p : ℕ) {c d : Fin 3} (cd : c ≠ d) : Rl th (originalTrialCore MP s₀ f p) (colM c d) (Nc c d) :=
  field_col (FCP.WardDiag.cr_growth (f, p)) (FCP.ConsumerNT.core_GC f p) cd

#print axioms rl_bracket
#print axioms rl_fix
#print axioms row_all
#print axioms field_row
#print axioms field_col
#print axioms core_row
#print axioms core_col
end
end FCP.GenAct
