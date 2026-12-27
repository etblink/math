import PlaneCovariance

/-! LOCAL CANDIDATE, not qualified. Obligation D7 of `PROOF_OBLIGATION_ODD`: the slice bound in every direction, by transport, and integrated over the frozen vector.

The projection on the lowest level is used in direction 8 only. For another direction the function is moved by the original rotations, which keep the generated module, and the energy density moves with it. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.AllDirections
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.ValleyForm FCP.ValleyBound FCP.ValleyChart FCP.WeightRestriction FCP.OddComponent FCP.SliceGap FCP.FibreGap
open FCP.SliceTypeBound (rot rot_eq)
local notation "M" => pairedAlgebraData
local notation "U'" => pairedPlaneCoreAction

theorem keeps_core {N : ℕ} (T : ℝ → SmoothCore N ≃ₗ[ℂ] SmoothCore N) (D : SmoothCore N →ₗ[ℂ] SmoothCore N) (h0 : ∀ f x, T 0 f x = f x) (hd : ∀ f x t, HasDerivAt (fun s => T s f x) (T t (D f) x) t) (W : Submodule ℂ (SmoothCore N)) [FiniteDimensional ℂ W] (hW : ∀ f ∈ W, D f ∈ W) (t : ℝ) {f : SmoothCore N} (hf : f ∈ W) : T t f ∈ W :=
  FCP.ModuleAction.keeps (X := Boson N) (F := Fermion N) FCP.PlaneCovariance.ev (fun _ _ h => DFunLike.ext _ _ h) (fun s => (T s).toLinearMap) D (fun f => DFunLike.ext _ _ (h0 f)) hd W hW t hf

theorem action_velocity (i : SpaceIndex) (hi : i ≠ 8) (f : SmoothCore 2) (x : Boson 2) (t : ℝ) : HasDerivAt (fun s => U' i s f x) (U' i t (FCP.ZeroModeInvariance.gen i f) x) t := by
  have h := FCP.ZeroModeInvariance.action_deriv i hi f x t
  rwa [FCP.ZeroModeInvariance.gen_action i hi] at h

attribute [local irreducible] FCP.CoreRotation.rotation in
theorem gen_mem (i : SpaceIndex) (hi : i ≠ 8) (W : Submodule ℂ (SmoothCore 2)) (hW : Stable (rot M) (fun _ => True) W) (f : SmoothCore 2) (hf : f ∈ W) : FCP.ZeroModeInvariance.gen i f ∈ W := by
  have h := hW i 8 trivial trivial f hf
  have e : rot M i 8 f = FCP.CoreRotation.rotation M i 8 f := congrArg (fun T : Module.End ℂ (SmoothCore 2) => T f) (rot_eq M hi)
  have e2 : FCP.ZeroModeInvariance.gen i f = Complex.I • rot M i 8 f := by rw [e]; rfl
  rw [e2]; exact W.smul_mem Complex.I h

/-- A finite-dimensional space stable under the generators is kept by the group. -/
theorem kept (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (W : Submodule ℂ (SmoothCore 2)) [FiniteDimensional ℂ W] (hW : Stable (rot M) (fun _ => True) W) {f : SmoothCore 2} (hf : f ∈ W) : U' i t f ∈ W :=
  keeps_core (U' i) (FCP.ZeroModeInvariance.gen i) (FCP.ZeroModeInvariance.action_zero i) (action_velocity i hi) W (gen_mem i hi W hW) t hf

/-- Every vector is reached from the positive half-axis 8 by turns in the planes `(i, 8)`. -/
theorem reach (P : (Fin 9 → ℝ) → Prop) (hP : ∀ (i : Fin 9), i ≠ 8 → ∀ (t : ℝ) (n : Fin 9 → ℝ), P (fun k => if k = i then Real.cos t * n i - Real.sin t * n 8 else if k = 8 then Real.cos t * n 8 + Real.sin t * n i else n k) → P n)
    (h0 : ∀ r : ℝ, 0 ≤ r → P (fun k => if k = 8 then r else 0)) : ∀ n, P n := by
  have key : ∀ k : ℕ, ∀ n : Fin 9 → ℝ, (∀ i : Fin 9, k ≤ i.val → i ≠ 8 → n i = 0) → P n := by
    intro k; induction k with
    | zero =>
      intro n h
      by_cases h8 : 0 ≤ n 8
      · have e : n = fun k => if k = 8 then n 8 else 0 := funext fun i => by
          by_cases hi : i = 8
          · subst hi; simp
          · rw [ite_eq_right hi, h i (Nat.zero_le _) hi]
        rw [e]; exact h0 _ h8
      · refine hP 0 (by decide) Real.pi n ?_
        have e : (fun k : Fin 9 => if k = 0 then Real.cos Real.pi * n 0 - Real.sin Real.pi * n 8 else if k = 8 then Real.cos Real.pi * n 8 + Real.sin Real.pi * n 0 else n k) = fun k => if k = 8 then -n 8 else 0 := funext fun i => by
          have z := h 0 (Nat.zero_le _) (by decide)
          rw [Real.cos_pi, Real.sin_pi, z]
          by_cases hi : i = 0
          · subst hi; simp
          · by_cases hi8 : i = 8
            · subst hi8; simp
            · simp [hi, hi8, h i (Nat.zero_le _) hi8]
        rw [e]; exact h0 _ (by linarith)
    | succ k ih =>
      intro n h
      by_cases hk : k < 8
      · let i : Fin 9 := ⟨k, by omega⟩
        have hi : i ≠ 8 := fun e => by have := congrArg Fin.val e; simp [i] at this; omega
        obtain ⟨t, ht⟩ := FCP.Transport.exists_move (n i) (n 8)
        refine hP i hi t n (ih _ fun j hj hj8 => ?_)
        by_cases hji : j = i
        · simp only [hji, ite_true]; exact ht
        · have : j.val ≠ k := fun e => hji (Fin.ext e)
          simp only [hji, hj8, ite_false]
          exact h j (by omega) hj8
      · exact ih n fun i hi hi8 => absurd (Fin.ext (by have := i.isLt; change i.val = 8; omega)) hi8
  exact fun n => key 9 n fun i hi _ => absurd i.isLt (by omega)
section Turn
variable {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1)

/-- The frozen vector turned by the plane rotation. -/
def turnU (i : SpaceIndex) (t : ℝ) (u : U) : U := WithLp.toLp 2 fun k => ∑ l, realSpatialPlaneRotation i t l k * u l

theorem turnU_norm (i : SpaceIndex) (t : ℝ) (u : U) : ‖turnU i t u‖ = ‖u‖ := by
  have hT : (realSpatialPlaneRotation i t).transpose * (realSpatialPlaneRotation i t).transpose.transpose = 1 := by rw [Matrix.transpose_transpose]; exact (realSpatialPlaneRotation_orthogonal i t).1
  have h : ‖turnU i t u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact orth_sum_sq (𝕜 := ℝ) (E := ℝ) hT fun l => u l
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem turn_pt (i : SpaceIndex) (t : ℝ) (c : Fin 3) (u : U) (y : FCP.SliceBound.Y) : orbitalPlaneIsometry i t (pt hR c u y) = pt hR c (turnU i t u) (turnIso (realSpatialPlaneRotation_orthogonal i t).2 y) := by
  apply PiLp.ext; rintro ⟨k, a⟩
  rw [orbitalPlaneIsometry_apply, pt_apply]
  change _ = R c a * (∑ l, realSpatialPlaneRotation i t l k * u l) + ∑ m : Fin 2, R (c.succAbove m) a * ∑ l, realSpatialPlaneRotation i t l k * y (l, m)
  simp only [pt_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

theorem turn_integral (i : SpaceIndex) (t : ℝ) (c : Fin 3) (u : U) (F : Boson 2 → ℝ) : ∫ y, F (orbitalPlaneIsometry i t (pt hR c u y)) = ∫ y, F (pt hR c (turnU i t u) y) := by
  simp only [turn_pt hR]
  exact (turnIso (realSpatialPlaneRotation_orthogonal i t).2).measurePreserving.integral_comp (turnIso (realSpatialPlaneRotation_orthogonal i t).2).toHomeomorph.measurableEmbedding fun y => F (pt hR c (turnU i t u) y)

/-- The bound on the slice over `u`, for all functions of a space. -/
def Bound (d : ℝ) (c : Fin 3) (W : Submodule ℂ (SmoothCore 2)) (u : U) : Prop := ∀ f ∈ W, d * ‖u‖ * ∫ y, ‖f (pt hR c u y)‖ ^ 2 ≤ ∫ y, density (R c) f (pt hR c u y)

/-- **Transport.** -/
theorem transport (d : ℝ) (c : Fin 3) (W : Submodule ℂ (SmoothCore 2)) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (keep : ∀ s, ∀ f ∈ W, U' i s f ∈ W) (u : U) (h : Bound hR d c W (turnU i t u)) : Bound hR d c W u := fun f hf => by
  have hg := h _ (keep (-t) f hf)
  have e : ∀ x, U' i t (U' i (-t) f) x = f x := fun x => by rw [← FCP.ZeroModeInvariance.action_add, add_neg_cancel, FCP.ZeroModeInvariance.action_zero]
  have e' : U' i t (U' i (-t) f) = f := DFunLike.ext _ _ e
  rw [turnU_norm, ← turn_integral hR i t c u fun x => ‖U' i (-t) f x‖ ^ 2, ← turn_integral hR i t c u (density (R c) (U' i (-t) f))] at hg
  have e1 : ∀ x, ‖U' i (-t) f (orbitalPlaneIsometry i t x)‖ = ‖f x‖ := fun x => by rw [← FCP.PlaneCovariance.norm_action, e]
  have e2 : ∀ x, density (R c) (U' i (-t) f) (orbitalPlaneIsometry i t x) = density (R c) f x := fun x => by rw [← FCP.PlaneCovariance.density_covariance i hi, e']
  simp only [e1, e2] at hg
  exact hg

theorem turnU_formula (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (n : Fin 9 → ℝ) : turnU i t (WithLp.toLp 2 n) = WithLp.toLp 2 fun k => if k = i then Real.cos t * n i - Real.sin t * n 8 else if k = 8 then Real.cos t * n 8 + Real.sin t * n i else n k := by
  apply PiLp.ext; intro k
  have h := congrArg (fun x : Boson 2 => x (k, (0 : Fin 3))) (FCP.Transport.plane_valley i hi t n fun _ => 1)
  simp only [orbitalPlaneIsometry_apply] at h
  change ∑ l, realSpatialPlaneRotation i t l k * (1 * n l * 1) = 1 * _ * 1 at h
  simp only [one_mul, mul_one] at h
  exact h

/-- **Every direction**, once direction 8 is known. -/
theorem all_directions (d : ℝ) (c : Fin 3) (W : Submodule ℂ (SmoothCore 2)) (keep : ∀ (i : SpaceIndex), i ≠ 8 → ∀ s, ∀ f ∈ W, U' i s f ∈ W) (h : ∀ r : ℝ, 0 ≤ r → Bound hR d c W (WithLp.toLp 2 fun k => if k = 8 then r else 0)) (u : U) : Bound hR d c W u :=
  reach (fun n => Bound hR d c W (WithLp.toLp 2 n)) (fun i hi t n hb => transport hR d c W i hi t (keep i hi) _ (by rw [turnU_formula i hi]; exact hb)) h u.ofLp
end Turn

#print axioms kept
#print axioms reach
#print axioms all_directions
end
end FCP.AllDirections
