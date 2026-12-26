import EvenWaves

/-! LOCAL CANDIDATE, not qualified. Answer to the caution of the independent reading of 2026-12-26.

`W h_m` is defined by the linear relations of one function. For `m ≥ 1` it is **not** a rotation-stable subspace, so it is not an isotypic sector: one rotation carries all of `W h_m` to vectors orthogonal to `W h_m`, and `W h_m` is not zero. For `m = 0` it is stable (`EvenWaves.zero_wave`). -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.WeightSlice
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.Rotated FCP.PartialWaves FCP.EvenWaves
open FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
attribute [local instance] pairedRotationAmbient_topologicalGroup

local notation "P₀" => pairedGaugeData.physicalSpace

/-- Reflection of the axes 1 and 2: a rotation by `π`. -/
def d (k : SpaceIndex) : ℝ := if k = 1 ∨ k = 2 then -1 else 1

theorem d_sq (k : SpaceIndex) : d k * d k = 1 := by unfold d; split_ifs <;> norm_num

/-- Some rotation of the group replaces `h_m` by its complex conjugate. -/
theorem exists_flip : ∃ f : PairedRotationGroup, ∀ (m : ℕ) (x : Boson 2), wave m (turn (space f) x) = starRingEnd ℂ (wave m x) := by
  have h1 : (Matrix.diagonal d).transpose * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, funext d_sq, Matrix.diagonal_one]
  have hu : (Matrix.diagonal d : Matrix SpaceIndex SpaceIndex ℝ) ∈ unitary (Matrix SpaceIndex SpaceIndex ℝ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hdet : (Matrix.diagonal d : Matrix SpaceIndex SpaceIndex ℝ).det = 1 := by
    rw [Matrix.det_diagonal]
    change ∏ i : Fin 9, d i = 1
    have h2 : ∀ i : Fin 9, d i = (if i = 1 then -1 else 1) * (if i = 2 then -1 else 1) := fun i => by
      unfold d
      by_cases a1 : i = 1
      · subst a1; simp
      · by_cases a2 : i = 2 <;> simp [a1, a2]
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
  obtain ⟨g, hg, hR⟩ := FCP.FullRotations.space_onto ⟨_, hu⟩ hdet
  refine ⟨⟨g, Subgroup.le_topologicalClosure _ hg⟩, fun m x => ?_⟩
  have hs : space ⟨g, Subgroup.le_topologicalClosure _ hg⟩ = Matrix.diagonal d := congrArg Subtype.val hR
  rw [hs]
  have ht : ∀ (k : SpaceIndex) (C : ColorIndex 2), turn (Matrix.diagonal d) x (k, C) = d k * x (k, C) := fun k C => by
    rw [turn_apply, Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq]
    · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw : ∀ C : Fin 3, Wave.w 0 1 (turn (Matrix.diagonal d) x) C = starRingEnd ℂ (Wave.w 0 1 x C) := fun C => by
    have e0 : turn (Matrix.diagonal d) x ((0 : Fin 9), C) = x ((0 : Fin 9), C) := (ht 0 C).trans (by rw [show d 0 = 1 from by unfold d; simp]; exact one_mul _)
    have e1 : turn (Matrix.diagonal d) x ((1 : Fin 9), C) = -x ((1 : Fin 9), C) := (ht 1 C).trans (by rw [show d 1 = -1 from by unfold d; simp]; exact neg_one_mul _)
    unfold Wave.w
    rw [e0, e1, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  unfold wave Wave.h Wave.p
  rw [map_pow, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun C _ => by rw [hw, map_pow]

theorem turn_mul (a b : PairedRotationGroup) (x : Boson 2) : turn (space (a * b)) x = turn (space b) (turn (space a) x) := by
  ext q
  obtain ⟨k, C⟩ := q
  rw [turn_apply, turn_apply, show space (a * b) = space a * space b from rfl]
  simp only [turn_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

theorem act_comp (a b : PairedRotationGroup) (v : FullL2 2) : act (a * b) v = act a (act b v) := pairedRotationL2_mul _ _ v

/-- **For `m ≥ 1` one rotation carries `W h_m` to vectors orthogonal to `W h_m`.** -/
theorem exists_orthogonal {m : ℕ} (hm : m ≠ 0) : ∃ f : PairedRotationGroup, ∀ v w : P₀, v ∈ W (wave m) → w ∈ W (wave m) → inner ℂ (act f (v : FullL2 2)) (w : FullL2 2) = (0 : ℂ) := by
  obtain ⟨f, hf⟩ := exists_flip
  refine ⟨f, fun v w hv hw => ?_⟩
  obtain ⟨k, hk⟩ := exists_phase (Real.pi / (4 * m))
  set c : ℂ := (Complex.exp (((Real.pi / (4 * m) : ℝ) : ℂ) * Complex.I) ^ 2) ^ m with hc
  have hcc : c * c = -1 := by
    rw [hc, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    push_cast; field_simp; ring
  have h1 : act k (w : FullL2 2) = c • (w : FullL2 2) := eigen (hk m) hw
  have hz : ∀ x, ∑ j : Fin 2, (![1, -(starRingEnd ℂ c)] : Fin 2 → ℂ) j * wave m (turn (space ((![k * f, f] : Fin 2 → PairedRotationGroup) j)) x) = 0 := fun x => by
    rw [Fin.sum_univ_two]
    change 1 * wave m (turn (space (k * f)) x) + -(starRingEnd ℂ c) * wave m (turn (space f) x) = 0
    rw [turn_mul, hf, hf, hk, map_mul]; ring
  have h2 : ∑ j : Fin 2, (![1, -(starRingEnd ℂ c)] : Fin 2 → ℂ) j • act ((![k * f, f] : Fin 2 → PairedRotationGroup) j) (v : FullL2 2) = 0 := (mem_W _ v).mp hv ⟨2, _, _, hz⟩
  rw [Fin.sum_univ_two] at h2
  change (1 : ℂ) • act (k * f) (v : FullL2 2) + (-(starRingEnd ℂ c)) • act f (v : FullL2 2) = 0 at h2
  rw [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero, act_comp] at h2
  let U : FullL2 2 →ₗᵢ[ℂ] FullL2 2 := ⟨(act k).toLinearMap, pairedRotationL2_norm (k : RotationAmbient)⟩
  have h3 : inner ℂ (act k (act f (v : FullL2 2))) (act k (w : FullL2 2)) = inner ℂ (act f (v : FullL2 2)) (w : FullL2 2) := U.inner_map_map _ _
  rw [h2, h1, inner_smul_left, inner_smul_right, Complex.conj_conj, ← mul_assoc, hcc] at h3
  linear_combination (-1 / 2 : ℂ) * h3

/-- `W h_m` is not zero. -/
theorem exists_ne_zero (m : ℕ) : ∃ v ∈ W (wave m), v ≠ 0 := by
  obtain ⟨u, h1, h2, -⟩ := near m le_rfl one_pos
  exact ⟨_, h2, fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1⟩

/-- **`W h_m` is stable under all rotations if and only if `m = 0`.** So for `m ≥ 1` it is not an isotypic sector. -/
theorem stable_iff (m : ℕ) : (∀ g : PairedRotationGroup, ∀ v ∈ W (wave m), actP g v ∈ W (wave m)) ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨f, hf⟩ := exists_orthogonal hm
    obtain ⟨v, hv, h0⟩ := exists_ne_zero m
    have h1 := hf v (actP f v) hv (h f v hv)
    rw [actP_coe] at h1
    have h2 : act f (v : FullL2 2) = 0 := inner_self_eq_zero.mp h1
    have h3 : ‖act f (v : FullL2 2)‖ = ‖(v : FullL2 2)‖ := pairedRotationL2_norm _ _
    rw [h2] at h3
    exact h0 (Subtype.ext (norm_eq_zero.mp (h3.symm.trans norm_zero)))
  · rintro rfl g v hv
    have h1 := (zero_wave v).mp hv
    have h2 : actP g v = v := Subtype.ext (fixed_all h1 g)
    rw [h2]; exact hv

#print axioms exists_flip
#print axioms exists_orthogonal
#print axioms exists_ne_zero
#print axioms stable_iff
end
end FCP.WeightSlice
