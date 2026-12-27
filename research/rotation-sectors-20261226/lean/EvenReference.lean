import PairAction
import RotationSector

/-! LOCAL CANDIDATE, not qualified. Obligation E4 of `PROOF_OBLIGATION_EVEN`: for every `m` a nonzero gauge-invariant core function with the highest-weight equations of `(2m,0,0,0)`, in a finite-dimensional stable space, that satisfies every relation of `RotationSector.V (wave m)`.

It is `(Σ_A (x_{8A} + i x_{7A})²)^m χ` with an invariant core function `χ` of RIS1. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.EvenReference
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.WeightRestriction FCP.TopWeight FCP.SliceTypeBound FCP.OddLevel FCP.Rotated FCP.PartialWaves FCP.RotationSector
open FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
attribute [local instance] pairedRotationAmbient_topologicalGroup
local notation "M" => pairedAlgebraData
local notation "avg" => pairedRotationHaarProjection

/-! ### The turn from the axes `(0,1)` to `(8,7)`, exactly. -/

theorem perm_sign : Equiv.Perm.sign (Estimate.perm 8 7) = 1 := by decide

/-- Some rotation of the group carries `p 0 1` to `p 8 7`, not only in absolute value. -/
theorem exact_turn : ∃ g : PairedRotationGroup, ∀ x : Boson 2, Wave.p 0 1 (turn (space g) x) = Wave.p 8 7 x := by
  have hab : (8 : Fin 9) ≠ 7 := by decide
  have hu : Estimate.signed (Estimate.perm 8 7) ∈ unitary (Matrix SpaceIndex SpaceIndex ℝ) := by
    have h1 := Estimate.signed_orthogonal (Estimate.perm 8 7)
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  obtain ⟨g, hg, hR⟩ := FCP.FullRotations.space_onto ⟨_, hu⟩ (Estimate.signed_det _)
  refine ⟨⟨g, Subgroup.le_topologicalClosure _ hg⟩, fun x => ?_⟩
  have hs : space ⟨g, Subgroup.le_topologicalClosure _ hg⟩ = Estimate.signed (Estimate.perm 8 7) := congrArg Subtype.val hR
  rw [hs]
  have s1 : Estimate.sgn (Estimate.perm 8 7) = 1 := by unfold Estimate.sgn; rw [perm_sign]; norm_num
  have h0 : ∀ C : Fin 3, turn (Estimate.signed (Estimate.perm 8 7)) x ((0 : Fin 9), C) = x ((8 : Fin 9), C) := fun C => by
    have := Estimate.turn_signed (Estimate.perm 8 7) x 0 C
    rw [Estimate.perm_zero hab] at this; refine this.trans ?_; unfold Estimate.signs; simp
  have h1 : ∀ C : Fin 3, turn (Estimate.signed (Estimate.perm 8 7)) x ((1 : Fin 9), C) = x ((7 : Fin 9), C) := fun C => by
    have := Estimate.turn_signed (Estimate.perm 8 7) x 1 C
    rw [Estimate.perm_one] at this; refine this.trans ?_; unfold Estimate.signs; simp [s1]
  unfold Wave.p Wave.w
  exact Finset.sum_congr rfl fun C _ => by rw [h0, h1]

/-! ### The invariant factor. -/
section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem zero_of_smul {A : Module.End ℂ V} {y f : V} (h : y = Complex.I • A f) (h0 : y = 0) : A f = 0 :=
  (smul_eq_zero.mp (h.symm.trans h0)).resolve_left Complex.I_ne_zero

theorem all_zero {J : Fin 9 → Fin 9 → Module.End ℂ V} (hJ : Rotations J) {f : V} (h : ∀ i, i ≠ 8 → J i 8 f = 0) (a b : Fin 9) : J a b f = 0 := by
  have h8 : ∀ i, J i 8 f = 0 := fun i => by
    by_cases hi : i = 8
    · subst hi; exact diag hJ 8 f
    · exact h i hi
  have h8' : ∀ i, J 8 i f = 0 := fun i => by rw [anti hJ i 8, h8, neg_zero]
  by_cases ha : a = 8
  · subst ha; exact h8' b
  · by_cases hb : b = 8
    · subst hb; exact h8 a
    · have h1 := comm hJ a 8 8 b f
      rw [h8 a, h8' b, h8 8, map_zero, map_zero, zero_add, ite_eq_left rfl, ite_eq_right ha, ite_eq_right (Ne.symm hb), sub_zero, sub_zero, ite_self, add_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem hw_zero {J : Fin 9 → Fin 9 → Module.End ℂ V} {f : V} (h : ∀ a b, J a b f = 0) : HW J 0 f :=
  ⟨by rw [h, zero_smul], fun k _ _ => by rw [h, h, smul_zero], fun i j _ _ _ _ => h i j⟩
end Algebra

theorem plane_fixed {f : SmoothCore 2} (hf : avg (coreToL2 f) = coreToL2 f) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) : pairedPlaneCoreAction i t f = f := by
  refine FCP.TypeStates.coreToL2_injective ?_
  rw [← pairedPlaneL2Action_core, ← pairedRotationL2_generator ⟨i, hi⟩ t]
  exact fixed_all hf ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨(⟨i, hi⟩, t), rfl⟩)⟩

theorem gen_fixed {f : SmoothCore 2} (hf : avg (coreToL2 f) = coreToL2 f) (i : SpaceIndex) (hi : i ≠ 8) : FCP.ZeroModeInvariance.gen i f = 0 := by
  refine DFunLike.ext _ _ fun x => ?_
  have h1 := FCP.AllDirections.action_velocity i hi f x 0
  simp only [plane_fixed hf i hi] at h1
  rw [FCP.ZeroModeInvariance.action_zero] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- An invariant core function is annihilated by the rotation generators. -/
theorem rot_fixed {f : SmoothCore 2} (hf : avg (coreToL2 f) = coreToL2 f) (a b : Fin 9) : rot M a b f = 0 :=
  all_zero (FCP.FrameField.rot_rotations M) (fun i hi => zero_of_smul (FCP.GenRot.gen_rot i hi f) (gen_fixed hf i hi)) a b

/-! ### The reference vector. -/

theorem poly_wave (x : Boson 2) : poly x = Wave.p 8 7 x := by
  unfold poly Wave.p Wave.w; rw [Fin.sum_univ_three]

theorem powers {f : SmoothCore 2} (hf : avg (coreToL2 f) = coreToL2 f) (hG : f ∈ pairedGaugeData.invariantCore) (m : ℕ) : ∃ (p : SmoothCore 2) (F : Submodule ℂ (SmoothCore 2)), FiniteDimensional ℂ F ∧ Stable (rot M) (fun _ => True) F ∧ p ∈ F ∧
    p ∈ pairedGaugeData.invariantCore ∧ HW (rot M) (2 * m : ℂ) p ∧ p = smoothMultiplier (Wave.h 8 7 m) (h_smooth 8 7 m) f := by
  obtain ⟨X, hXv, -, hXx⟩ := FCP.HeavyNonzero.exists_coord M
  induction m with
  | zero =>
    refine ⟨f, Submodule.span ℂ {f}, inferInstance, fun a b _ _ v hv => ?_, Submodule.mem_span_singleton_self f, hG, ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, rot_fixed hf, smul_zero]; exact Submodule.zero_mem _
    · rw [Nat.cast_zero, mul_zero]; exact hw_zero (rot_fixed hf)
    · refine DFunLike.ext _ _ fun x => ?_
      rw [smoothMultiplier_apply]; unfold Wave.h; rw [pow_zero, one_smul]
  | succ m ih =>
    obtain ⟨p, F, h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨F', g1, g2, g3⟩ := enlarge_sq hXv h1 h2 h3
    refine ⟨sq X p, F', g1, g2, g3, sq_invariant (sq_core hXx) h4, ?_, ?_⟩
    · rw [show (2 * ((m + 1 : ℕ) : ℂ)) = 2 * m + 1 + 1 by push_cast; ring]; exact sq_hw hXv h5
    · refine DFunLike.ext _ _ fun x => ?_
      rw [sq_core hXx, h6, smoothMultiplier_apply, smoothMultiplier_apply, poly_wave, smul_smul]
      unfold Wave.h; rw [pow_succ']

/-- **E4.** -/
theorem exists_reference (m : ℕ) : ∃ (p : SmoothCore 2) (F : Submodule ℂ (SmoothCore 2)), FiniteDimensional ℂ F ∧ Stable (rot M) (fun _ => True) F ∧ p ∈ F ∧ p ∈ pairedGaugeData.invariantCore ∧ HW (rot M) (2 * m : ℂ) p ∧ p ≠ 0 ∧
    ∀ r : FullRelation (wave m), ∑ j, r.c j • act (r.g j) (coreToL2 p) = 0 := by
  obtain ⟨L, -, hL, f, hG, hf, hpos, hz, -⟩ := far_energy (le_refl (0 : ℝ)) 0 one_pos
  obtain ⟨p, F, h1, h2, h3, h4, h5, h6⟩ := powers hf hG m
  refine ⟨p, F, h1, h2, h3, h4, h5, fun h0 => ?_, fun r => ?_⟩
  · have k1 := Estimate.lower m hf (by positivity : 0 ≤ L / 2) fun x hx => hz x (Or.inl hx)
    rw [← Estimate.norm_pair (show (8 : Fin 9) ≠ 7 by decide) m hf, ← h6, h0, map_zero, norm_zero] at k1
    have k2 : 0 < (((L / 2) ^ 2 / 9) ^ m) ^ 2 * ‖coreToL2 f‖ ^ 2 := by positivity
    norm_num at k1
    exact absurd k1 (not_le.mpr k2)
  · obtain ⟨g₀, hg⟩ := exact_turn
    rw [h6, Finset.sum_congr rfl fun j _ => by rw [act_mul (r.g j) (h_smooth 8 7 m) (fixed_all hf (r.g j)), ← map_smul], ← map_sum]
    have h0 : ∑ j, r.c j • smoothMultiplier (fun x => Wave.h 8 7 m (turn (space (r.g j)) x)) ((h_smooth 8 7 m).comp (turn_smooth _)) f = 0 := by
      ext x : 1
      have h1 : (∑ j, r.c j • smoothMultiplier (fun x => Wave.h 8 7 m (turn (space (r.g j)) x)) ((h_smooth 8 7 m).comp (turn_smooth _)) f) x = ∑ j, r.c j • smoothMultiplier (fun x => Wave.h 8 7 m (turn (space (r.g j)) x)) ((h_smooth 8 7 m).comp (turn_smooth _)) f x := by
        rw [_root_.sum_apply]; rfl
      have h7 : ∀ j, Wave.h 8 7 m (turn (space (r.g j)) x) = wave m (turn (space (r.g j * g₀)) x) := fun j => by
        rw [WeightSlice.turn_mul]; unfold wave Wave.h; rw [hg]
      rw [h1, Finset.sum_congr rfl fun j _ => by rw [smoothMultiplier_apply, smul_smul, h7 j], ← Finset.sum_smul, r.zero g₀ x, zero_smul]; rfl
    rw [h0, map_zero]

#print axioms exact_turn
#print axioms rot_fixed
#print axioms exists_reference
end
end FCP.EvenReference
