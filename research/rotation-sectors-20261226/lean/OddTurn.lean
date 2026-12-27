import OddFamily
import VectorFamily
import ZeroModeInvariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD62RotationFactorDerivatives

/-! LOCAL CANDIDATE, not qualified. Witness for `OddSpace.oddPhysical`, third part: the functions `v_k` rotate like the coordinates. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.OddTurn
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.WeakRotation FCP.BFSSSU2GaugeG1A Polynomial FCP.OddFamily
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18G (planeFiber)

local notation "M" => pairedAlgebraData

/-! ### Rotations. -/

theorem fibre_L (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (y : Boson 2) : planeFiber M i t (L (orbitalPlaneIsometry i t y)) = L y := by
  rw [L_Z, L_Z]; exact FieldPowers.Z_plane X i hi t y

theorem cross_turn {S : Matrix (Fin 9) (Fin 9) ℝ} {R : EuclideanSpace ℝ (Fin 9 × Fin 3) → EuclideanSpace ℝ (Fin 9 × Fin 3)} (hR : ∀ y j c, R y (j, c) = ∑ l, S l j * y (l, c)) (k : Fin 9) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (p : Fin 9 × Fin 3) :
    cross k (R x) p = ∑ l, S l k * R (cross l x) p := by
  obtain ⟨j, c⟩ := p
  rw [cross_space (fun i a => hR x i a) k j c]
  exact Finset.sum_congr rfl fun l _ => by rw [hR]

theorem turn_apply (i : SpaceIndex) (t : ℝ) (y : EuclideanSpace ℝ (Fin 9 × Fin 3)) (j : Fin 9) (c : Fin 3) : orbitalPlaneIsometry i t y (j, c) = ∑ l : Fin 9, realSpatialPlaneRotation i t l j * y (l, c) := orbitalPlaneIsometry_apply i t y j c

theorem lin_turn {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Fin 9 × Fin 3 → E} {l₀ : EuclideanSpace ℝ (Fin 9 × Fin 3) → E} (h : ∀ y, l₀ y = ∑ p : Fin 9 × Fin 3, y p • κ p)
    {S : Matrix (Fin 9) (Fin 9) ℝ} {R : EuclideanSpace ℝ (Fin 9 × Fin 3) → EuclideanSpace ℝ (Fin 9 × Fin 3)} (hR : ∀ y j c, R y (j, c) = ∑ l, S l j * y (l, c)) (k : Fin 9) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) :
    l₀ (cross k (R x)) = ∑ l, S l k • l₀ (R (cross l x)) := by
  simp only [h, cross_turn hR, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem L_turn (i : SpaceIndex) (t : ℝ) (k : Fin 9) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) : L (cross k (orbitalPlaneIsometry i t x)) = ∑ l : Fin 9, realSpatialPlaneRotation i t l k • L (orbitalPlaneIsometry i t (cross l x)) := by
  obtain ⟨κ, h⟩ := exists_coeff
  exact lin_turn h (turn_apply i t) k x

theorem push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E ≃ₗᵢ[ℂ] E) (c : ℂ) (r : Fin 9 → ℝ) (w z : Fin 9 → E) (h : ∀ l, T (w l) = z l) :
    T (c • ∑ l, r l • w l) = ∑ l, r l • c • z l := by
  rw [map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul, h, smul_comm]

/-- **The family rotates like the coordinates**, at every angle. -/
theorem action_v (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (k : Fin 9) (x : Boson 2) :
    pairedPlaneCoreAction i t (v k) x = ∑ l : Fin 9, realSpatialPlaneRotation i t l k • v l x := by
  rw [pairedPlaneCoreAction_apply, v_apply, cutoff_isometry, L_turn]
  exact push (planeFiber M i t) _ _ _ _ fun l => fibre_L i hi t (cross l x)

open scoped Matrix.Norms.Operator in
theorem entry_deriv (i l k : SpaceIndex) : HasDerivAt (fun t : ℝ => realSpatialPlaneRotation i t l k) (realSpatialPlaneGenerator i l k) 0 :=
  ((Matrix.entryLinearMap ℝ ℝ l k).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (FCP.BFSSP3AuxHardyG18HBD62.spatialRotation_hasDerivAt_zero i)

theorem generator_sum {F : Type*} [AddCommGroup F] [Module ℝ F] (i k : SpaceIndex) (w : Fin 9 → F) :
    ∑ l : Fin 9, realSpatialPlaneGenerator i l k • w l = (if k = 8 then w i else 0) - if k = i then w 8 else 0 := by
  have h : ∀ l, realSpatialPlaneGenerator i l k = (if l = i ∧ k = 8 then 1 else 0) - if l = 8 ∧ k = i then 1 else 0 := fun l => by
    unfold realSpatialPlaneGenerator
    rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    simp only [eq_comm]
  simp only [h, sub_smul, Finset.sum_sub_distrib, ite_and, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem gen_v (i : SpaceIndex) (hi : i ≠ 8) (k : Fin 9) (x : Boson 2) :
    FCP.ZeroModeInvariance.gen i (v k) x = (if k = 8 then v i x else 0) - if k = i then v 8 x else 0 := by
  have h1 := FCP.ZeroModeInvariance.action_deriv_zero i hi (v k) x
  have h2 : HasDerivAt (fun t : ℝ => ∑ l : Fin 9, realSpatialPlaneRotation i t l k • v l x) (∑ l : Fin 9, realSpatialPlaneGenerator i l k • v l x) 0 :=
    HasDerivAt.fun_sum fun l _ => (entry_deriv i l k).smul_const (v l x)
  exact (h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => action_v i hi t k x))).trans (generator_sum i k fun l => v l x)

theorem unpack {N : ℕ} {r a b : SmoothCore N} (p q : Prop) [Decidable p] [Decidable q] (h : ∀ x, (Complex.I • r) x = (if p then a x else 0) - if q then b x else 0) :
    r = (if q then Complex.I • b else 0) - if p then Complex.I • a else 0 := by
  have h1 : Complex.I • r = (if p then a else 0) - if q then b else 0 := DFunLike.ext _ _ fun x => by
    rw [h]
    have hs : ∀ f g : SmoothCore N, (f - g) x = f x - g x := fun _ _ => rfl
    have hz : (0 : SmoothCore N) x = 0 := rfl
    rw [hs]; split_ifs <;> simp only [hz]
  have h2 : r = (-Complex.I) • Complex.I • r := by rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [h2, h1]
  split_ifs <;> simp only [sub_zero, zero_sub, smul_sub, smul_neg, neg_smul, smul_zero, neg_neg, sub_neg_eq_add]
  abel

/-- **`v` is a vector family** for the original rotation generators. -/
theorem v_isVec : FCP.VectorFamily.IsVec (FCP.SliceTypeBound.rot M) v :=
  FCP.VectorFamily.isVec_of_planes (FCP.FrameField.rot_rotations M) 8 fun i hi k => by
    rw [FCP.SliceTypeBound.rot_eq _ hi]
    exact unpack _ _ (gen_v i hi k)

#print axioms v_isVec
end
end FCP.OddTurn
