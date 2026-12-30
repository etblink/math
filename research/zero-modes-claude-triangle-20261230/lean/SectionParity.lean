import FieldPackage
import LowRecords
import Transport

/-! LOCAL CANDIDATE, not qualified. Opposite parities are orthogonal, for every section of the FIXED52 trial.

A `9 × 3` matrix `x` has rank at most three, so some product of plane rotations of the nine rows carries `x` to `-x`
(`row_parity`: every function of `x` invariant under the row rotations is even). The literal cores of all three
families are covariant under the eight planes `(i,8)` (donors `original_fixed52_all_families_plane_of_seed_fixed`,
`original_fixed52_planeUnitary_fixed`), and a section of degree `d` satisfies `P(-x) = (-1)^d P(x)`. Hence, at every `x`:
* `mass_parity`: `gM P_l P_r = 0` if `deg l + deg r` is odd;
* `yukawa_parity`: `Re ⟪P_l, Y P_r⟫ = 0` if `deg l + deg r` is even;
* `tau_parity`: `gT P_l P_r = 0` if `deg l + deg r` is odd.
All 16 sections, all families, any widths. No finite certificate is used. Frozen zeros are not used either. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.SectionParity
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.DiagonalForm FCP.QuarticForm FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSFixed52ChargeIBP
open scoped InnerProductSpace

/-! ### Row rotations -/
def RowInv (f : Pt → ℝ) : Prop := ∀ i j, i ≠ j → ∀ t x, f (rowRot i j t x) = f x

theorem rot_i (i j : Fin 9) (t : ℝ) (x : Pt) (a : Fin 3) : rowRot i j t x (i, a) = Real.cos t * x (i, a) + Real.sin t * x (j, a) := by
  unfold rowRot; rw [ite_eq_left rfl]
theorem rot_j {i j : Fin 9} (h : i ≠ j) (t : ℝ) (x : Pt) (a : Fin 3) : rowRot i j t x (j, a) = -Real.sin t * x (i, a) + Real.cos t * x (j, a) := by
  unfold rowRot; rw [ite_eq_right h.symm, ite_eq_left rfl]
theorem rot_k {i j k : Fin 9} (h : k ≠ i) (h' : k ≠ j) (t : ℝ) (x : Pt) (a : Fin 3) : rowRot i j t x (k, a) = x (k, a) := by
  unfold rowRot; rw [ite_eq_right h, ite_eq_right h']

/-- The planes `(i,8)` generate all planes. -/
theorem all_planes {f : Pt → ℝ} (h : ∀ i, i ≠ 8 → ∀ t x, f (rowRot i 8 t x) = f x) : RowInv f := by
  intro i j hij t x
  by_cases hj : j = 8
  · subst hj; exact h i hij t x
  by_cases hi : i = 8
  · subst hi
    have : rowRot 8 j t x = rowRot j 8 (-t) x := by
      funext ⟨k, a⟩
      by_cases h1 : k = 8
      · subst h1; rw [rot_i, rot_j hj, Real.sin_neg, Real.cos_neg]; ring
      · by_cases h2 : k = j
        · subst h2; rw [rot_j hij, rot_i, Real.sin_neg, Real.cos_neg]; ring
        · rw [rot_k h1 h2, rot_k h2 h1]
    rw [this]; exact h j hj _ x
  have e : rowRot i j t x = rowRot j 8 (Real.pi / 2) (rowRot i 8 t (rowRot j 8 (-(Real.pi / 2)) x)) := by
    funext ⟨k, a⟩
    by_cases h1 : k = i
    · subst h1
      rw [rot_i, rot_k hij hi, rot_i, rot_k hij hi, rot_j hj]; simp
    · by_cases h2 : k = j
      · subst h2
        rw [rot_j hij, rot_i, rot_j hi, rot_k h1 hj, rot_k hij hi, rot_j hj]; simp
      · by_cases h3 : k = 8
        · subst h3
          rw [rot_k h1 h2, rot_j hj, rot_k (Ne.symm hij) hj, rot_i]; simp
        · rw [rot_k h1 h2, rot_k h2 h3, rot_k h1 h3, rot_k h2 h3]
  rw [e, h j hj, h i hi, h j hj]

/-- `y` is reached from `x` by row rotations, as seen by invariant functions. -/
def Reach (x y : Pt) : Prop := ∀ f, RowInv f → f y = f x

/-- An angle that clears one entry. -/
theorem angle (a b : ℝ) : ∃ t, -Real.sin t * a + Real.cos t * b = 0 := by
  obtain ⟨t, h⟩ := FCP.Transport.exists_move b a
  exact ⟨t, by linarith⟩

/-- Clear column `a` below row `a` (as an index of `Fin 9`), keeping the zeros of the earlier columns. -/
theorem clear_col (a : Fin 3) (x : Pt) (hx : ∀ b : Fin 3, b < a → ∀ j : Fin 9, b.val < j.val → x (j, b) = 0) (n : ℕ) :
    ∃ y, Reach x y ∧ (∀ b : Fin 3, b < a → ∀ j : Fin 9, b.val < j.val → y (j, b) = 0) ∧ ∀ j : Fin 9, a.val < j.val → j.val < n → y (j, a) = 0 := by
  induction n with
  | zero => exact ⟨x, fun _ _ => rfl, hx, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases hn : a.val < n ∧ n < 9
    · let i : Fin 9 := embed a
      let j : Fin 9 := ⟨n, hn.2⟩
      have iv : i.val = a.val := rfl
      have hij : i ≠ j := fun e => by have := congrArg Fin.val e; change a.val = n at this; omega
      obtain ⟨t, ht⟩ := angle (y (i, a)) (y (j, a))
      refine ⟨rowRot i j t y, fun f hf => (hf i j hij t y).trans (h1 f hf), fun b hb k hk => ?_, fun k hk hk' => ?_⟩
      · have hb' : b.val < a.val := hb
        by_cases k1 : k = i
        · subst k1; rw [rot_i, h2 b hb i (by omega), h2 b hb j (by change b.val < n; omega)]; ring
        · by_cases k2 : k = j
          · subst k2; rw [rot_j hij, h2 b hb i (by omega), h2 b hb j (by change b.val < n; omega)]; ring
          · rw [rot_k k1 k2]; exact h2 b hb k hk
      · by_cases k2 : k = j
        · subst k2; rw [rot_j hij]; exact ht
        · have k1 : k ≠ i := fun e => by rw [e, iv] at hk; exact lt_irrefl _ hk
          rw [rot_k k1 k2]
          exact h3 k hk (by have : k.val ≠ n := fun e => k2 (Fin.ext e); omega)
    · refine ⟨y, h1, h2, fun k hk hk' => h3 k hk ?_⟩
      have := k.isLt
      by_contra c
      exact hn ⟨by omega, by omega⟩

/-- Only the first three rows are needed. -/
theorem reduce (x : Pt) : ∃ y, Reach x y ∧ ∀ j : Fin 9, 3 ≤ j.val → ∀ a, y (j, a) = 0 := by
  obtain ⟨y0, r0, -, z0⟩ := clear_col 0 x (fun b hb => absurd hb (Fin.not_lt_zero b)) 9
  have lt1 : ∀ b : Fin 3, b < 1 → b = 0 := by decide
  have lt2 : ∀ b : Fin 3, b < 2 → b = 0 ∨ b = 1 := by decide
  obtain ⟨y1, r1, k1, z1⟩ := clear_col 1 y0 (fun b hb j hj => by rw [lt1 b hb] at hj ⊢; exact z0 j hj j.isLt) 9
  obtain ⟨y2, r2, k2, z2⟩ := clear_col 2 y1 (fun b hb j hj => by
    rcases lt2 b hb with e | e
    · subst e; exact k1 0 (by decide) j hj
    · subst e; exact z1 j hj j.isLt) 9
  refine ⟨y2, fun f hf => ((r2 f hf).trans (r1 f hf)).trans (r0 f hf), fun j hj a => ?_⟩
  have c : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases c a with e | e | e
  · subst e; exact k2 0 (by decide) j (by change 0 < _; omega)
  · subst e; exact k2 1 (by decide) j (by change 1 < _; omega)
  · subst e; exact z2 j (by change 2 < _; omega) j.isLt

/-- **An invariant function of nine rows of length three is even.** -/
theorem row_parity {f : Pt → ℝ} (hf : RowInv f) (x : Pt) : f (-x) = f x := by
  have hn : RowInv fun x => f (-x) := fun i j h t x => by
    have : -rowRot i j t x = rowRot i j t (-x) := by
      funext ⟨k, a⟩
      change -rowRot i j t x (k, a) = _
      by_cases h1 : k = i
      · subst h1; rw [rot_i, rot_i]; simp only [Pi.neg_apply]; ring
      · by_cases h2 : k = j
        · subst h2; rw [rot_j h, rot_j h]; simp only [Pi.neg_apply]; ring
        · rw [rot_k h1 h2, rot_k h1 h2]; rfl
    change f (-rowRot i j t x) = f (-x)
    rw [this]; exact hf i j h t _
  obtain ⟨y, r, z⟩ := reduce x
  have e : rowRot 0 3 Real.pi (rowRot 1 3 Real.pi (rowRot 2 3 Real.pi y)) = -y := by
    funext ⟨k, a⟩
    have z3 := z 3 (by decide) a
    change _ = -y (k, a)
    have c : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ (3 ≤ k.val ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3) := by revert k; decide
    rcases c with e | e | e | e | ⟨e, e0, e1, e2, e3⟩
    · subst e; rw [rot_i, rot_j (by decide), rot_j (by decide), rot_k (by decide) (by decide), rot_k (by decide) (by decide), rot_k (by decide) (by decide), z3]; simp
    · subst e; rw [rot_k (by decide) (by decide), rot_i, rot_j (by decide), rot_k (by decide) (by decide), z3]; simp
    · subst e; rw [rot_k (by decide) (by decide), rot_k (by decide) (by decide), rot_i, z3]; simp
    · subst e; rw [rot_j (by decide), rot_j (by decide), rot_j (by decide), z3]; simp
    · rw [rot_k e0 e3, rot_k e1 e3, rot_k e2 e3, z k e]; simp
  have h1 : f (-x) = f (-y) := (r _ hn).symm
  rw [h1, ← e, hf 0 3 (by decide), hf 1 3 (by decide), hf 2 3 (by decide)]
  exact r f hf

/-! ### Derivatives along isometries, for any space -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

theorem rp_unitary (U : V →L[ℂ] V) (hU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) (a b : V) : rp (U a) (U b) = rp a b := by unfold rp; rw [hU]
theorem rp_sum_l {κ : Type*} (s : Finset κ) (f : κ → V) (w : V) : rp (∑ k ∈ s, f k) w = ∑ k ∈ s, rp (f k) w := by
  unfold rp; rw [sum_inner, map_sum]
theorem rp_sum_r {κ : Type*} (s : Finset κ) (f : κ → V) (w : V) : rp w (∑ k ∈ s, f k) = ∑ k ∈ s, rp w (f k) := by
  unfold rp; rw [inner_sum, map_sum]

/-- The trace of a form over an orthonormal basis does not see an isometry. -/
theorem trace_iso (A B : E →L[ℝ] V) (R : E ≃ₗᵢ[ℝ] E) : ∑ e, rp (A (R (ed e))) (B (R (ed e))) = ∑ e, rp (A (ed e)) (B (ed e)) := by
  have x (w : E) : w = ∑ f, w f • ed f := by
    ext i; simp [ed, Pi.single_apply, Finset.sum_apply]
  have o (f f' : ι) : ∑ e, (R (ed e)) f * (R (ed e)) f' = if f = f' then 1 else 0 := by
    have c (e f : ι) : (R (ed e)) f = ⟪R.symm (ed f), ed e⟫_ℝ := by
      rw [← R.inner_map_map, R.apply_symm_apply]; simp [ed, EuclideanSpace.inner_single_left]
    have c' (e f : ι) : (R (ed e)) f = ⟪ed e, R.symm (ed f)⟫_ℝ := by rw [c, real_inner_comm]
    have s := (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner (R.symm (ed f)) (R.symm (ed f'))
    simp only [EuclideanSpace.basisFun_apply] at s
    have r : ∑ e, (R (ed e)) f * (R (ed e)) f' = ∑ e, ⟪R.symm (ed f), EuclideanSpace.single e 1⟫_ℝ * ⟪EuclideanSpace.single e 1, R.symm (ed f')⟫_ℝ :=
      sum_congr rfl fun e _ => congrArg₂ (· * ·) (c e f) (c' e f')
    rw [r, s, R.symm.inner_map_map]; simp [ed, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have t (e : ι) : rp (A (R (ed e))) (B (R (ed e))) = ∑ f, ∑ f', (R (ed e)) f * (R (ed e)) f' * rp (A (ed f)) (B (ed f')) := by
    conv_lhs => rw [x (R (ed e)), map_sum, map_sum, rp_sum_l]
    refine sum_congr rfl fun f _ => ?_
    rw [rp_sum_r]
    exact sum_congr rfl fun f' _ => by rw [map_smul, map_smul, rp_smul_left, rp_smul_right]; ring
  simp only [t]
  rw [sum_comm]; refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, o, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- Covariance passes to the derivative. -/
theorem dP_cov {P : E → V} (hP : P.HasTemperateGrowth) (U : V →L[ℂ] V) (R : E ≃ₗᵢ[ℝ] E) (h : ∀ x, U (P (R x)) = P x) (x v : E) :
    U (fderiv ℝ P (R x) (R v)) = fderiv ℝ P x v := by
  have d (y) : HasFDerivAt P (fderiv ℝ P y) y := ((hP.1.differentiable (by simp)).differentiableAt).hasFDerivAt
  have a := ((U.restrictScalars ℝ).hasFDerivAt (x := P (R x))).comp x ((d (R x)).comp x R.toContinuousLinearEquiv.hasFDerivAt)
  have b : HasFDerivAt P _ x := a.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (h y).symm)
  exact (congrArg (fun L : E →L[ℝ] V => L v) (b.unique (d x)))

theorem dP_neg {P : E → V} (hP : P.HasTemperateGrowth) {c : ℝ} (h : ∀ x, P (-x) = c • P x) (e : ι) (x : E) : dP P e (-x) = (-c) • dP P e x := by
  have d (y) : HasFDerivAt P (fderiv ℝ P y) y := ((hP.1.differentiable (by simp)).differentiableAt).hasFDerivAt
  have a := (d (-x)).comp x (hasFDerivAt_id x).neg
  have b : HasFDerivAt (fun y => c • P y) _ x := a.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (h y).symm)
  have k := congrArg (fun L : E →L[ℝ] V => L (ed e)) (b.unique ((d x).const_smul c))
  have k' : fderiv ℝ P (-x) (-(ed e)) = c • fderiv ℝ P x (ed e) := k
  unfold dP; rw [map_neg] at k'; rw [neg_smul, ← k', neg_neg]
end Generic

/-! ### The literal sections -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

open private planeProjection rotation_trig from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD45OrbitalFiniteTurns in
/-- The donor isometry is a row rotation. -/
theorem plane_row (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) : (orbitalPlaneIsometry i t x).ofLp = rowRot i 8 (-t) x.ofLp := by
  funext ⟨k, C⟩
  refine (orbitalPlaneIsometry_apply i t x k C).trans ?_
  have h : ∀ l, realSpatialPlaneRotation i t l k = (if l = k then 1 else 0) + (Real.cos t - 1) * ((if i = l ∧ i = k then 1 else 0) + (if 8 = l ∧ 8 = k then 1 else 0)) + Real.sin t * ((if i = l ∧ 8 = k then 1 else 0) - (if 8 = l ∧ i = k then 1 else 0)) := fun l => by
    rw [rotation_trig i hi]
    unfold planeProjection realSpatialPlaneGenerator
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
    ring
  have h1 : ∀ (a b : Fin 9) (f : Fin 9 → ℝ), ∑ l, (if a = l ∧ b = k then (1 : ℝ) else 0) * f l = if b = k then f a else 0 := fun a b f => by
    by_cases hb : b = k <;> simp [hb]
  have h2 : ∑ l, (if l = k then (1 : ℝ) else 0) * x (l, C) = x (k, C) := by simp
  have h3 : ∑ l : Fin 9, realSpatialPlaneRotation i t l k * x (l, C) =
      ∑ l, (if l = k then (1 : ℝ) else 0) * x (l, C) + (Real.cos t - 1) * (∑ l, (if i = l ∧ i = k then (1 : ℝ) else 0) * x (l, C) + ∑ l, (if 8 = l ∧ 8 = k then (1 : ℝ) else 0) * x (l, C)) +
        Real.sin t * (∑ l, (if i = l ∧ 8 = k then (1 : ℝ) else 0) * x (l, C) - ∑ l, (if 8 = l ∧ i = k then (1 : ℝ) else 0) * x (l, C)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by rw [h l]; ring
  refine h3.trans ?_
  rw [h2, h1 i i fun l => x (l, C), h1 8 8 fun l => x (l, C), h1 i 8 fun l => x (l, C), h1 8 i fun l => x (l, C)]
  by_cases h4 : k = i
  · subst h4; rw [rot_i, Real.cos_neg, Real.sin_neg]; simp [Ne.symm hi]; ring
  · by_cases h5 : k = 8
    · subst h5; rw [rot_j hi, Real.cos_neg, Real.sin_neg]; simp [hi]; ring
    · rw [rot_k h4 h5]; simp [Ne.symm h4, Ne.symm h5]

/-- The unitary of the plane `(i,8)`. -/
def Up (i : Fin 9) (t : ℝ) : Fermion 2 →L[ℂ] Fermion 2 := (FCP.BFSSP3AuxHardyG18G.planeUnitary MP i t : Fermion 2 →L[ℂ] Fermion 2)
theorem Up_inner (i : Fin 9) (t : ℝ) (a b : Fermion 2) : ⟪Up i t a, Up i t b⟫_ℂ = ⟪a, b⟫_ℂ :=
  (Unitary.linearIsometryEquiv (FCP.BFSSP3AuxHardyG18G.planeUnitary MP i t)).inner_map_map a b

/-- Covariance under the eight planes. -/
def Cov (P : Boson 2 → Fermion 2) : Prop := ∀ i, i ≠ 8 → ∀ t x, Up i t (P (orbitalPlaneIsometry i t x)) = P x

theorem core_cov (f : Family) (p : ℕ) : Cov (originalTrialCore MP s₀ f p) := fun i hi t x =>
  FCP.BFSSFixed52Independent.original_fixed52_all_families_plane_of_seed_fixed i hi t x p f (FCP.BFSSFixed52Independent.original_fixed52_planeUnitary_fixed i hi t)

theorem inv_plane {f : Pt → ℝ} (h : RowInv f) {i : Fin 9} (hi : i ≠ 8) (t : ℝ) (x : Boson 2) : f (orbitalPlaneIsometry i t x).ofLp = f x.ofLp := by
  rw [plane_row i hi, h i 8 hi]
theorem scalars_plane {i : Fin 9} (hi : i ≠ 8) (t : ℝ) (x : Boson 2) :
    invariantS (trialCoordinates (orbitalPlaneIsometry i t x)) = invariantS (trialCoordinates x) ∧ invariantU (trialCoordinates (orbitalPlaneIsometry i t x)) = invariantU (trialCoordinates x) := by
  constructor
  · rw [FCP.LowRecords.s_norm, FCP.LowRecords.s_norm, LinearIsometryEquiv.norm_map]
  · exact inv_plane (f := uu) (fun i j h t x => uu_inv.row i j h t x) hi t x

section ListCov
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
theorem map_list {α : Type*} {F : W → W} (h0 : F 0 = 0) (ha : ∀ a b, F (a + b) = F a + F b) (hs : ∀ (r : ℝ) a, F (r • a) = r • F a) (L : List α) (c : α → ℝ) (g g' : α → W)
    (h : ∀ a, F (g a) = g' a) : F (L.map fun a => c a • g a).sum = (L.map fun a => c a • g' a).sum := by
  induction L with
  | nil => exact h0
  | cons a L ih => rw [List.map_cons, List.sum_cons, ha, ih, hs, h, List.map_cons, List.sum_cons]
end ListCov
section RealClm
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
theorem clm_real (U : W →L[ℂ] W) (r : ℝ) (w : W) : U (r • w) = r • U w := by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
theorem yv_neg [CompleteSpace W] (T : FCP.ColourSpin.Idx → W →L[ℂ] W) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (w : W) : yv T (-x) w = -yv T x w := by
  unfold yv; rw [← smul_neg, ← sum_neg_distrib]; congr 1
  exact sum_congr rfl fun p _ => by change (-(x p)) • _ = _; rw [neg_smul]
theorem rp_neg_right (u w : W) : rp u (-w) = -rp u w := by unfold rp; rw [inner_neg_right, map_neg]
end RealClm

/-- A row with its power raised by `e`. -/
def rowE (e : ℕ) (ρ : BFSSFixed52.Row) (x : Boson 2) : Fermion 2 :=
  (invariantS (trialCoordinates x) ^ ρ.sPower * invariantU (trialCoordinates x) ^ ρ.uPower) • originalTrialCore MP s₀ ρ.family (ρ.power + e) x
theorem rowE_cov (e : ℕ) (ρ : BFSSFixed52.Row) : Cov (rowE e ρ) := fun i hi t x => by
  unfold rowE; rw [clm_real, core_cov _ _ i hi, (scalars_plane hi t x).1, (scalars_plane hi t x).2]

/-- `Y^e P_l`. -/
def secE (e : ℕ) (l : ℕ × ℕ) (x : Boson 2) : Fermion 2 := ((rowsAt l).map fun ρ => (ρ.coefficient : ℝ) • rowE e ρ x).sum
theorem secE_cov (e : ℕ) (l : ℕ × ℕ) : Cov (secE e l) := fun i hi t x =>
  map_list (F := fun w => Up i t w) (map_zero (Up i t)) (map_add (Up i t)) (clm_real (Up i t)) (rowsAt l) _ _ _ fun ρ => rowE_cov e ρ i hi t x
theorem secE_zero (l : ℕ × ℕ) : secE 0 l = sec MP s₀ l := rfl

theorem yv_add (x : Boson 2) (u w : Fermion 2) : yv th x (u + w) = yv th x u + yv th x w := by rw [← FCP.LowRecords.Y_literal, map_add, FCP.LowRecords.Y_literal, FCP.LowRecords.Y_literal]
theorem yv_nil (x : Boson 2) : yv th x 0 = 0 := by rw [← FCP.LowRecords.Y_literal, map_zero]
theorem fam_succ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (K : TrialColor → SpaceIndex → A) (f : Family) (p : ℕ) (x : TrialCoordinates) :
    familyOperator K f (p + 1) x = coreY K x * familyOperator K f p x := by
  unfold familyOperator; rw [pow_succ', mul_assoc]
theorem yv_fam (f : Family) (p : ℕ) (x : Boson 2) : yv th x (originalTrialCore MP s₀ f p x) = originalTrialCore MP s₀ f (p + 1) x := by
  rw [← FCP.LowRecords.Y_literal, FieldPowers.field_eq]
  unfold originalTrialCore
  rw [fam_succ, mul_apply_eq_comp]
theorem secE_one (l : ℕ × ℕ) (x : Boson 2) : yv th x (sec MP s₀ l x) = secE 1 l x :=
  map_list (F := yv th x) (yv_nil x) (yv_add x) (yv_real th x) (rowsAt l) _ _ _ fun ρ => by
    refine (yv_real th x _ _).trans ?_
    rw [yv_fam]; rfl

/-! ### The forms -/
/-- The value at `-x`, from invariance. -/
theorem even_form {F : Boson 2 → ℝ} (h : ∀ i, i ≠ 8 → ∀ t x, F (orbitalPlaneIsometry i t x) = F x) (x : Boson 2) : F (-x) = F x := by
  have r : RowInv fun p => F (WithLp.toLp 2 p) := all_planes fun i hi t p => by
    have a := plane_row i hi (-t) (WithLp.toLp 2 p)
    rw [neg_neg] at a
    have : WithLp.toLp 2 (rowRot i 8 t p) = orbitalPlaneIsometry i (-t) (WithLp.toLp 2 p) := by rw [← a]; rfl
    change F (WithLp.toLp 2 (rowRot i 8 t p)) = _
    rw [this]; exact h i hi _ _
  exact row_parity r x.ofLp

theorem mass_inv {P Q : Boson 2 → Fermion 2} (hP : Cov P) (hQ : Cov Q) (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) :
    gM P Q (orbitalPlaneIsometry i t x) = gM P Q x := by
  unfold gM; rw [← rp_unitary (Up i t) (Up_inner i t), hP i hi, hQ i hi]

theorem tau_inv {P Q : Boson 2 → Fermion 2} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) (hP : Cov P) (hQ : Cov Q) (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) :
    gT P Q (orbitalPlaneIsometry i t x) = gT P Q x := by
  unfold gT dP
  rw [← trace_iso (fderiv ℝ P (orbitalPlaneIsometry i t x)) (fderiv ℝ Q (orbitalPlaneIsometry i t x)) (orbitalPlaneIsometry i t)]
  refine sum_congr rfl fun e _ => ?_
  rw [← rp_unitary (Up i t) (Up_inner i t), dP_cov gP (Up i t) (orbitalPlaneIsometry i t) (hP i hi t), dP_cov gQ (Up i t) (orbitalPlaneIsometry i t) (hQ i hi t)]

theorem sec_neg (l : ℕ × ℕ) (x : Boson 2) : sec MP s₀ l (-x) = ((-1 : ℝ) ^ l.2) • sec MP s₀ l x := by
  rw [← sec_hom, neg_one_smul]
theorem sign_odd {a b : ℕ} (h : ¬ Even (a + b)) : (-1 : ℝ) ^ a * (-1) ^ b = -1 := by
  rw [← pow_add]; exact (Nat.not_even_iff_odd.mp h).neg_one_pow

/-- **Mass forms of opposite parity vanish**, all sections. -/
theorem mass_parity {l r : ℕ × ℕ} (h : ¬ Even (l.2 + r.2)) (x : Boson 2) : gM (sec MP s₀ l) (sec MP s₀ r) x = 0 := by
  have a := even_form (mass_inv (secE_cov 0 l) (secE_cov 0 r)) x
  rw [secE_zero, secE_zero] at a
  have b : gM (sec MP s₀ l) (sec MP s₀ r) (-x) = -gM (sec MP s₀ l) (sec MP s₀ r) x := by
    unfold gM; rw [sec_neg, sec_neg, rp_smul_left, rp_smul_right, ← mul_assoc, sign_odd h]; ring
  linarith

/-- **`τ` forms of opposite parity vanish**, all sections. -/
theorem tau_parity {l r : ℕ × ℕ} (h : ¬ Even (l.2 + r.2)) (x : Boson 2) : gT (sec MP s₀ l) (sec MP s₀ r) x = 0 := by
  have a := even_form (tau_inv (sec_growth MP s₀ l) (sec_growth MP s₀ r) (secE_zero l ▸ secE_cov 0 l) (secE_zero r ▸ secE_cov 0 r)) x
  have b : gT (sec MP s₀ l) (sec MP s₀ r) (-x) = -gT (sec MP s₀ l) (sec MP s₀ r) x := by
    unfold gT; rw [← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [dP_neg (sec_growth MP s₀ l) (sec_neg l), dP_neg (sec_growth MP s₀ r) (sec_neg r), rp_smul_left, rp_smul_right]
    generalize rp (dP (sec MP s₀ l) e x) (dP (sec MP s₀ r) e x) = c
    linear_combination c * sign_odd h
  linarith

/-- **Yukawa forms of equal parity vanish**, all sections. -/
theorem yukawa_parity {l r : ℕ × ℕ} (h : Even (l.2 + r.2)) (x : Boson 2) : rp (sec MP s₀ l x) (yv th x (sec MP s₀ r x)) = 0 := by
  have a := even_form (mass_inv (secE_cov 0 l) (secE_cov 1 r)) x
  unfold gM at a
  have n : yv th (-x) (sec MP s₀ r (-x)) = -(((-1 : ℝ) ^ r.2) • yv th x (sec MP s₀ r x)) :=
    (yv_neg th x (sec MP s₀ r (-x))).trans (congrArg Neg.neg ((congrArg (yv th x) (sec_neg r x)).trans (yv_real th x ((-1 : ℝ) ^ r.2) (sec MP s₀ r x))))
  rw [secE_zero, ← secE_one, ← secE_one, n, sec_neg, rp_smul_left, rp_neg_right, rp_smul_right] at a
  have s : (-1 : ℝ) ^ l.2 * (-1) ^ r.2 = 1 := by rw [← pow_add]; exact h.neg_one_pow
  generalize rp (sec MP s₀ l x) (yv th x (sec MP s₀ r x)) = c at a ⊢
  have k : -(((-1 : ℝ) ^ l.2 * (-1) ^ r.2) * c) = c := by linear_combination a
  rw [s] at k; linarith

#print axioms row_parity
#print axioms mass_parity
#print axioms tau_parity
#print axioms yukawa_parity

end
end FCP.SectionParity
