import SeedSquares
import Transport

/-! The first anchor moment of the literal invariant fermion vector.

`‖s‖ = 1` and `‖Y(anchorRay) s‖² = 80/3` for `s = originalFixed52Seed`, `Y x` the original fermion
field. The integers `8072064` and `430510080` come from `SeedSquares`; the operator binding is the
donor `packedAxisEight_original`, with its phase `i` and the factor `1/√2` of `coreY_anchorRay`. -/

set_option maxRecDepth 4096

namespace FCP.AnchorMoment
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedMask
open FCP.AnchorSwap FCP.SwapRecords FCP.SeedSquares FCP.BFSSFixed52Independent
open scoped BigOperators

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

/-- Norm of packed coordinates with integer values. -/
theorem int_norm {n k : ℕ} (hk : n = k) (c : EuclideanSpace ℂ (Fin n)) (f : ℕ → ℤ)
    (h : ∀ m : Fin n, c m = ((f m.val : ℤ) : ℂ)) {v : ℤ} (hv : ∑ m ∈ Finset.range k, f m * f m = v) :
    ‖c‖ ^ 2 = (v : ℝ) := by
  subst hk
  rw [EuclideanSpace.norm_sq_eq, ← hv, Finset.sum_range, Int.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs, Int.cast_mul, sq]

theorem size : 2 ^ 24 = 256 * 65536 := by norm_num

/-- `‖literalPackedSeed‖² = 8072064`. -/
theorem packed_norm : ‖literalPackedSeed‖ ^ 2 = 8072064 := by
  have h := int_norm size literalPackedSeed seedCoefficient (fun _ => rfl) seed_squares
  exact_mod_cast h

/-- **`‖B literalPackedSeed‖² = 430510080`** for the literal sixteen-term contraction `B`. -/
theorem packed_swap_norm : ‖packedAxisEight literalPackedSeed‖ ^ 2 = 430510080 := by
  have h := int_norm size (packedAxisEight literalPackedSeed) swapSeed (fun m => by
    rw [packedAxisEight_swap, swapSeed, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Int.cast_mul _ _).symm) swap_squares
  exact_mod_cast h

/-- The literal invariant vector has norm one. -/
theorem seed_unit : ‖s₀‖ = 1 := by
  have h : ‖s₀‖ ^ 2 = 1 := by
    unfold originalFixed52Seed
    rw [norm_smul, packedCarrier_norm, mul_pow, packed_norm, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- **`‖K₀,₈ s‖² = 160/3`** for the original operator `K`. -/
theorem anchor_K : ‖originalTrialK pairedAlgebraData 0 8 s₀‖ ^ 2 = 160 / 3 := by
  have h : originalTrialK pairedAlgebraData 0 8 s₀ =
      (1 / Real.sqrt 8072064 : ℝ) • Complex.I • packedCarrier (packedAxisEight literalPackedSeed) := by
    unfold originalFixed52Seed
    rw [← Complex.coe_smul, map_smul, packedAxisEight_original, Complex.coe_smul]
  rw [h, norm_smul, norm_smul, Complex.norm_I, one_mul, packedCarrier_norm, mul_pow, packed_swap_norm,
    Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **`‖Y(anchorRay) s‖² = 80/3`**, `Y` the original massless fermion field. -/
theorem anchor_Y : ‖FieldPowers.Y anchorRay s₀‖ ^ 2 = 80 / 3 := by
  rw [FieldPowers.field_eq, coreY_anchorRay, norm_smul, mul_pow, anchor_K, Real.norm_eq_abs, sq_abs,
    div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end

#print axioms packed_norm
#print axioms packed_swap_norm
#print axioms seed_unit
#print axioms anchor_Y

end FCP.AnchorMoment
