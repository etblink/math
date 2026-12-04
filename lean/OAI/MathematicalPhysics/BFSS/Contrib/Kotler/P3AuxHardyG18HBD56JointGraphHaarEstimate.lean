import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD55JointGraphHaarAverage

/-! Quantitative stability of the original joint graph Haar average. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD56
noncomputable section
open OAI.BFSSQuantum MeasureTheory
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD54 FCP.BFSSP3AuxHardyG18HBD55
open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] pairedRotationAmbient_topologicalGroup pairedCompactRotationGroup_compact

private theorem spinEntry_norm_le_one (g : RotationAmbient) (b c : SpinIndex) :
    ‖(↑(pairedRotationSpinMatrix g b c) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact entry_norm_bound_of_unitary (g.2.1).property b c

private theorem spinSum_norm_le {E : Type*} [SeminormedAddCommGroup E]
    (f : SpinIndex → E) (r : ℝ) (h : ∀ b, ‖f b‖ ≤ r) : ‖∑ b, f b‖ ≤ 16 * r := by
  calc
    ‖∑ b, f b‖ ≤ ∑ b, ‖f b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : SpinIndex, r := Finset.sum_le_sum fun b _ => h b
    _ = 16 * r := by simp [SpinIndex]

private theorem norm_smul_le_of_norm_le_one {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (z : ℂ) (x : E) (h : ‖z‖ ≤ 1) : ‖z • x‖ ≤ ‖x‖ := by
  rw [norm_smul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg x)

set_option maxHeartbeats 600000 in
private theorem graphAction_norm_le (g : RotationAmbient) (p : PairedGraphCarrier) :
    ‖pairedRotationGraphAction g p‖ ≤ 16 * ‖p‖ := by
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · change ‖pairedRotationL2 g p.1‖ ≤ _
    rw [pairedRotationL2_norm]
    exact (norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg p) (by norm_num))
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num : 0 ≤ (16 : ℝ))
      (norm_nonneg p))).2 fun b => ?_
    change ‖∑ c : SpinIndex, (↑(pairedRotationSpinMatrix g b c) : ℂ) •
      pairedRotationL2 g (p.2 c)‖ ≤ _
    refine spinSum_norm_le _ _ fun c => ?_
    calc
      _ ≤ ‖pairedRotationL2 g (p.2 c)‖ := norm_smul_le_of_norm_le_one _ _
        (spinEntry_norm_le_one g b c)
      _ = ‖p.2 c‖ := pairedRotationL2_norm g _
      _ ≤ ‖p‖ := (norm_le_pi_norm p.2 c).trans (norm_snd_le p)

private theorem graphColumnOrbit_norm_le (p : SpinIndex → PairedGraphCarrier)
    (g : PairedRotationGroup) (a : SpinIndex) :
    ‖pairedGraphColumnOrbit p g a‖ ≤ 256 * ‖p‖ := by
  unfold pairedGraphColumnOrbit
  calc
    _ ≤ 16 * (16 * ‖p‖) := by
      refine spinSum_norm_le _ _ fun b => ?_
      calc
        _ ≤ ‖pairedRotationGraphAction (g : RotationAmbient) (p b)‖ :=
          norm_smul_le_of_norm_le_one _ _ (spinEntry_norm_le_one (g⁻¹ : PairedRotationGroup) b a)
        _ ≤ 16 * ‖p b‖ := graphAction_norm_le (g : RotationAmbient) (p b)
        _ ≤ 16 * ‖p‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm p b) (by norm_num)
    _ = 256 * ‖p‖ := by rw [← mul_assoc]; norm_num

private theorem graphAction_sub (g : RotationAmbient) (p q : PairedGraphCarrier) :
    pairedRotationGraphAction g (p - q) =
      pairedRotationGraphAction g p - pairedRotationGraphAction g q := by
  apply Prod.ext
  · exact map_sub (pairedRotationL2 g) p.1 q.1
  · funext b
    change (∑ c : SpinIndex, (↑(pairedRotationSpinMatrix g b c) : ℂ) •
        pairedRotationL2 g (p.2 c - q.2 c)) =
      (∑ c : SpinIndex, (↑(pairedRotationSpinMatrix g b c) : ℂ) • pairedRotationL2 g (p.2 c)) -
        ∑ c : SpinIndex, (↑(pairedRotationSpinMatrix g b c) : ℂ) • pairedRotationL2 g (q.2 c)
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib]

private theorem graphColumnOrbit_sub (p q : SpinIndex → PairedGraphCarrier)
    (g : PairedRotationGroup) (a : SpinIndex) :
    pairedGraphColumnOrbit (p - q) g a =
      pairedGraphColumnOrbit p g a - pairedGraphColumnOrbit q g a := by
  simp only [pairedGraphColumnOrbit, Pi.sub_apply, graphAction_sub, smul_sub, Finset.sum_sub_distrib]

set_option maxHeartbeats 600000 in
/-- The probability average transfers a simultaneous tolerance in the original product norm. -/
theorem pairedGraphColumnAverage_dist_le (p q : SpinIndex → PairedGraphCarrier) (a : SpinIndex) :
    dist (pairedGraphColumnAverage p a) (pairedGraphColumnAverage q a) ≤ 256 * dist p q := by
  have hp := pairedGraphColumnOrbit_integrable p a
  have hq := pairedGraphColumnOrbit_integrable q a
  have hsub : pairedGraphColumnAverage (p - q) a =
      pairedGraphColumnAverage p a - pairedGraphColumnAverage q a := by
    simp only [pairedGraphColumnAverage, graphColumnOrbit_sub, integral_sub hp hq]
  rw [dist_eq_norm, dist_eq_norm, ← hsub]
  unfold pairedGraphColumnAverage
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := pairedRotationHaar)
      (Filter.Eventually.of_forall fun g => graphColumnOrbit_norm_le (p - q) g a))

#print axioms pairedGraphColumnAverage_dist_le
end
end FCP.BFSSP3AuxHardyG18HBD56
