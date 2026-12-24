import SliceTypeBound

/-! LOCAL CANDIDATE, not qualified. The fermion term of the frozen bound is the original massless fermion field at the frozen
configuration `x = r e_o ⊗ e_c`, integrated over the slice, and the frozen bound for a rotation type in that form. One slice; no cells,
no statement about the full Hamiltonian or its spectrum. -/
set_option autoImplicit false

namespace FCP.SliceField
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.FrozenInequality FCP.FrozenForm FCP.FrozenSource FCP.SliceBound FCP.SliceTypeBound
open FCP.CoreRotation (coord momentum majorana core_relations)

variable (o : Fin 9) (r : ℝ) (c : Fin 3)

theorem slice_norm_sq (f : SmoothCore 2) : ‖slice o r c f‖ ^ 2 = ∫ y, ‖f (emb o r c y)‖ ^ 2 := by
  have h := congrArg Complex.re (slice_inner o r c f f)
  have h2 : (∫ y, inner ℂ (f (emb o r c y)) (f (emb o r c y))) = ((∫ y, ‖f (emb o r c y)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      change inner ℂ (f (emb o r c y)) (f (emb o r c y)) = _
      rw [inner_self_eq_norm_sq_to_K]; norm_cast)
  rw [h2, Complex.ofReal_re] at h
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (slice o r c f)).symm.trans h

/-- `Σ β_rs θ_r θ_s` as an operator on the core. -/
def fieldOp (M : AlgebraData 2) (n : Fin 3 → ℝ) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2, beta M o n p q • (majorana M p.1 p.2).comp (majorana M q.1 q.2)

def evalAt (x : Boson 2) : SmoothCore 2 →ₗ[ℂ] Fermion 2 where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fieldOp_apply (M : AlgebraData 2) (n : Fin 3 → ℝ) (f : SmoothCore 2) (x : Boson 2) :
    fieldOp o M n f x = ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2, beta M o n p q • M.theta p.1 p.2 (M.theta q.1 q.2 (f x)) := by
  have h : fieldOp o M n f = ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2, beta M o n p q • majorana M p.1 p.2 (majorana M q.1 q.2 f) := by
    simp only [fieldOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  change evalAt x (fieldOp o M n f) = _
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  rfl

/-- **The fermion term is the original field at the frozen configuration.** -/
theorem quad_eq_field (M : AlgebraData 2) (hM : ∀ A B C, M.structureConstant A B C = Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C) (f : SmoothCore 2) :
    ((1 / 2 * (Real.sqrt 2 * r) : ℝ) : ℂ) *
        quad (slice o r c) (fun s : SpinIndex × Fin 3 => majorana M s.1 s.2) f (beta M o (Pi.single c 1)) =
      ∫ y, inner ℂ (f (emb o r c y)) (M.deformedFermionField 1 0 (rankOne o r (Pi.single c 1)) (f (emb o r c y))) := by
  have h1 : quad (slice o r c) (fun s : SpinIndex × Fin 3 => majorana M s.1 s.2) f (beta M o (Pi.single c 1)) =
      inner ℂ (slice o r c f) (slice o r c (fieldOp o M (Pi.single c 1) f)) := by
    have e1 : fieldOp o M (Pi.single c 1) f = ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2,
        beta M o (Pi.single c 1) p q • majorana M p.1 p.2 (majorana M q.1 q.2 f) := by
      simp only [fieldOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [e1, map_sum, inner_sum]
    change ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2, beta M o (Pi.single c 1) p q *
      inner ℂ (slice o r c (majorana M p.1 p.2 f)) (slice o r c (majorana M q.1 q.2 f)) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, inner_smul_right]
    exact congrArg (fun z : ℂ => beta M o (Pi.single c 1) p q * z) (sym_majorana o r c M p.1 p.2 f (majorana M q.1 q.2 f))
  rw [h1, slice_inner, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change _ * inner ℂ _ _ = inner ℂ _ _
  rw [fieldOp_apply, fermionField_rankOne M hM, inner_smul_right]

/-- The frozen energy density integrated over the slice `x_{·c} = r e_o`: transverse kinetic energy, transverse oscillator, and the
original fermion field at the frozen configuration. -/
def frozenEnergy (M : AlgebraData 2) (f : SmoothCore 2) : ℝ :=
  1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, ((∫ y, ‖momentum (N := 2) k (c.succAbove m) f (emb o r c y)‖ ^ 2) +
    2 * r ^ 2 * ∫ y, ‖coord (N := 2) k (c.succAbove m) f (emb o r c y)‖ ^ 2)) +
  (∫ y, inner ℂ (f (emb o r c y)) (M.deformedFermionField 1 0 (rankOne o r (Pi.single c 1)) (f (emb o r c y)))).re

/-- **Frozen bound for a rotation type, original paired SU(2) model.** Same hypotheses as `slice_type_bound`. -/
theorem frozenEnergy_type_bound (hr : 0 ≤ r) {i : Fin 9} (hi : i ≠ o) {X : Set (SmoothCore 2)}
    (hc : ∀ v ∈ X, ∃ w : ℂ, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o i v = w • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ i → rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o a v =
      (-Complex.I) • rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData i a v)
    (hW : FiniteDimensional ℂ (generated (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) X))
    {a b a' b' : Fin 9} (h : Axes o a b a' b') {N : ℝ}
    (hN : ∀ v ∈ X, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a b v + rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a' b' v = (N : ℂ) • v)
    (f : SmoothCore 2) (hf : f ∈ generated (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) X) :
    Real.sqrt 2 * r * (N - 2) * (∫ y, ‖f (emb o r c y)‖ ^ 2) ≤ frozenEnergy o r c FCP.BFSSSU2GaugeG1A.pairedAlgebraData f := by
  have k := slice_type_bound (o := o) (r := r) (c := c) FCP.BFSSSU2GaugeG1A.pairedAlgebraData hr hi hc hraise hW h hN f hf
  have hq := congrArg Complex.re (quad_eq_field o r c FCP.BFSSSU2GaugeG1A.pairedAlgebraData paired_structureConstant f)
  rw [Complex.re_ofReal_mul] at hq
  have h2 : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [hq, h2, slice_norm_sq] at k
  unfold frozenEnergy
  simp only [← slice_norm_sq] at k ⊢
  exact k

#print axioms quad_eq_field
#print axioms frozenEnergy_type_bound
end
end FCP.SliceField
