import ProjectedNorms
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68CCoreEnergyCompression

/-! LOCAL CANDIDATE, not qualified. **The regulated Hardy estimate with the grouped constant `C < 47/20`** on gauge-invariant covariant smooth columns.

The two pairings of HBD60 (`d = 2 Σ Re⟪Q_α f, w τ_α f⟫`, `c = Re (2 i Σ ⟪w Ξ_α f, w τ_α f⟫)`, `d = 2a + c`) are bounded in the three groups of the charge index. The compression to one column is HBD68B and HBD68C.
In contrast to HBD68A the columns must be gauge invariant: the charge energies are equal only there. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.ProjectedHardy
noncomputable section
open MeasureTheory Finset OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.GroupedPairing FCP.ChargeProjectors FCP.ProjectedNorms
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD59 FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD67B FCP.BFSSP3AuxHardyG18HBD68B FCP.BFSSP3AuxHardyG18HBD68C

/-! ### The three products. -/

theorem products : ((d 0 : ℝ) * q 0 = (9 / 28) ^ 2) ∧ ((d 1 : ℝ) * q 1 = 1 / 7) ∧ ((d 2 : ℝ) * q 2 = (1 / 28) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [d, q]

theorem d_nonneg (g : Fin 3) : (0 : ℝ) ≤ d g := by fin_cases g <;> norm_num [d]
theorem q_nonneg (g : Fin 3) : 0 ≤ q g := by fin_cases g <;> norm_num [q]

/-- `Σ_g √(d_g q_g) = S`. -/
theorem sum_products : ∑ g, √((d g : ℝ) * q g) = S := by
  obtain ⟨h0, h1, h2⟩ := products
  rw [Fin.sum_univ_three, h0, h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; unfold S; ring

theorem grouped_sum {κ e I₀ : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ e) : ∑ g, √(κ * d g * e) * √(q g * I₀) = √κ * S * √(e * I₀) := by
  rw [← sum_products, mul_sum, sum_mul]
  refine sum_congr rfl fun g _ => ?_
  have hg := mul_nonneg (d_nonneg g) (q_nonneg g)
  rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hκ (d_nonneg g)) he), ← Real.sqrt_mul hκ, ← Real.sqrt_mul (mul_nonneg hκ hg)]; congr 1; ring

/-- **The grouped mixed estimate**, for three lists in any Hilbert space. -/
theorem mixed_of_lists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u x v : SpinIndex → E) {a e I₀ dv cv : ℝ} (he : 0 ≤ e) (hI : 0 ≤ I₀) (hIa : I₀ ≤ a) (h1 : dv = 2 * a + cv)
    (h2 : dv = 2 * ∑ α, (inner ℂ (u α) (v α)).re) (h3 : cv = ((2 : ℂ) * (Complex.I * ∑ α, inner ℂ (x α) (v α))).re)
    (nu : ∀ g, ∑ α, ‖mix (P g) u α‖ ^ 2 = d g * e) (nx : ∀ g, ∑ α, ‖mix (P g) x α‖ ^ 2 = d g / 2 * I₀) (nv : ∀ g, ∑ α, ‖mix (P g) v α‖ ^ 2 = q g * I₀) :
    2 * a ≤ 2 * S * √(e * a) + √2 * S * a := by
  have b1 := pairing_le P P_symm P_idem P_sum u v (fun g => 1 * d g * e) (fun g => q g * I₀) (fun g => (nu g).le.trans_eq (by ring)) (fun g => (nv g).le)
  have b2 := pairing_le P P_symm P_idem P_sum x v (fun g => 1 / 2 * d g * I₀) (fun g => q g * I₀) (fun g => (nx g).le.trans_eq (by ring)) (fun g => (nv g).le)
  rw [grouped_sum zero_le_one he, Real.sqrt_one, one_mul] at b1
  rw [grouped_sum (by norm_num) hI, Real.sqrt_mul_self hI] at b2
  have c1 : dv ≤ 2 * (S * √(e * a)) := by
    rw [h2, ← Complex.re_sum]
    have := (Complex.re_le_norm _).trans (b1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hIa he)) S_pos.le))
    linarith
  have c2 : -cv ≤ 2 * (√(1 / 2) * S * a) := by
    have k1 := Complex.abs_re_le_norm ((2 : ℂ) * (Complex.I * ∑ α, inner ℂ (x α) (v α)))
    rw [← h3, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat] at k1
    have k2 := b2.trans (mul_le_mul_of_nonneg_left hIa (mul_nonneg (Real.sqrt_nonneg _) S_pos.le))
    linarith [neg_le_abs cv]
  have c3 : 2 * √(1 / 2 : ℝ) = √2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp; linarith
  have c4 : 2 * (√(1 / 2) * S * a) = √2 * S * a := by rw [← c3]; ring
  linarith

/-! ### The original columns. -/

/-- **The mixed estimate for a gauge-invariant core function** with the generator eigenvalue `2` and the ninth-axis moment. -/
theorem core_mixed {ε : ℝ} (hε : 0 < ε) (f : pairedGaugeData.invariantCore) (hJ : ∀ X, originalFourPlaneGeneratorValue pairedAlgebraData f.val X = (2 : ℂ) • f.val X) (hm : OriginalRegulatedNinthAxisMoment ε f.val) :
    2 * massValue hε f.val ≤ 2 * S * √(pairedAlgebraData.coreForm f.val * massValue hε f.val) + √2 * S * massValue hε f.val :=
  mixed_of_lists (I₀ := radial ε f.val) (fun α => coreToL2 (pairedAlgebraData.charge α f.val)) (fun α => coreToL2 (originalRegulatedWeightedXi pairedAlgebraData hε α f.val)) (fun α => coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε α f.val))
    (pairedAlgebraData.coreForm_nonneg f.val) (radial_nonneg ε f.val) (radial_le hε f.val) (diagonalValue_eq pairedAlgebraData hε f.val hJ) (originalRegulatedWeightedAnticommutator_diagonal_re pairedAlgebraData hε f.val)
    (congrArg Complex.re (originalRegulatedCutoffCorrection_integral pairedAlgebraData hε f.val)) (fun g => (charge_norm (P g) f).trans (by rw [P_sq])) (fun g => (xi_norm pairedAlgebraData (P g) hε f.val).trans (by rw [P_sq])) (fun g => tau_norm g hε f.val hm)

attribute [local irreducible] fourPlaneHighestSpinor

/-- The highest-spinor combination of a gauge-invariant column. -/
def top (φ : SpinIndex → pairedGaugeData.invariantCore) : pairedGaugeData.invariantCore := ∑ a, fourPlaneHighestSpinor a • φ a

theorem top_val (φ : SpinIndex → pairedGaugeData.invariantCore) : (top φ).val = ∑ a, fourPlaneHighestSpinor a • (φ a).val := by
  unfold top; rw [Submodule.coe_sum]; rfl

/-- **The regulated estimate for the highest-spinor combination.** -/
theorem top_hardy {ε : ℝ} (hε : 0 < ε) (φ : SpinIndex → pairedGaugeData.invariantCore) (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (∑ a, fourPlaneHighestSpinor a • (φ a).val))‖ ^ 2 ≤ C * pairedAlgebraData.coreForm (∑ a, fourPlaneHighestSpinor a • (φ a).val) := by
  have h := core_mixed hε (top φ) (by rw [top_val]; exact pairedHighestSpinorCore_eigen _ hc) (by rw [top_val]; exact originalRegulatedNinthAxisMoment_smoothColumn_sum hε _ hc _)
  rw [top_val] at h
  exact absorb (sq_nonneg _) (pairedAlgebraData.coreForm_nonneg _) h

/-- **The regulated estimate for each column.** -/
theorem column_hardy {ε : ℝ} (hε : 0 < ε) (φ : SpinIndex → pairedGaugeData.invariantCore) (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (φ a).val)‖ ^ 2 ≤ C * ‖coreToL2 (pairedAlgebraData.charge a (φ a).val)‖ ^ 2 := by
  have hpos : 0 < ∑ b, ‖fourPlaneHighestSpinor b‖ ^ 2 := by
    have hle := single_le_sum (f := fun b => ‖fourPlaneHighestSpinor b‖ ^ 2) (fun b _ => sq_nonneg _) (mem_univ (8 : SpinIndex))
    rw [fourPlaneHighestSpinor_coord_eight, norm_one, one_pow] at hle
    exact lt_of_lt_of_le one_pos hle
  have h := top_hardy hε φ hc
  rw [pairedReciprocal_column_norm_sq hε _ hc fourPlaneHighestSpinor a, pairedCoreForm_column _ hc fourPlaneHighestSpinor a, mul_left_comm C] at h
  exact ((mul_le_mul_iff_right₀ hpos).mp h).trans_eq (congrArg (C * ·) (FCP.BFSSCSQE0.originalBasisEnergy a (φ a)).symm)

theorem bound_of_near {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (R : E → F) (hR : Continuous R) (K : ℝ) (x y : E) (near : ∀ δ : ℝ, 0 < δ → ∃ x' y' : E, dist x' x < δ ∧ dist y' y < δ ∧ ‖R x'‖ ^ 2 ≤ K * ‖y'‖ ^ 2) :
    ‖R x‖ ^ 2 ≤ K * ‖y‖ ^ 2 := by
  have hcl : IsClosed {p : E × E | ‖R p.1‖ ^ 2 ≤ K * ‖p.2‖ ^ 2} := isClosed_le ((hR.comp continuous_fst).norm.pow 2) (continuous_const.mul (continuous_snd.norm.pow 2))
  refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun δ hδ => ?_ : (x, y) ∈ closure _)
  obtain ⟨x', y', h1, h2, h3⟩ := near δ hδ
  exact ⟨(x', y'), h3, by rw [dist_comm, Prod.dist_eq, max_lt_iff]; exact ⟨h1, h2⟩⟩

attribute [local irreducible] pairedAlgebraData pairedGaugeData originalReciprocalFullL2CLM

/-- **Limits in the graph** of the original charge. -/
theorem hardy_of_near {ε : ℝ} (hε : 0 < ε) (a : SpinIndex) (x y : FullL2 2) (near : ∀ δ : ℝ, 0 < δ → ∃ φ : SpinIndex → pairedGaugeData.invariantCore, PairedSmoothColumnIntertwines (fun b => (φ b).val) ∧
      dist (coreToL2 (φ a).val) x < δ ∧ dist (coreToL2 (pairedAlgebraData.charge a (φ a).val)) y < δ) : ‖originalReciprocalFullL2CLM hε x‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
  apply bound_of_near _ (originalReciprocalFullL2CLM hε).continuous _ x y
  intro δ hδ
  obtain ⟨φ, hc, h1, h2⟩ := near δ hδ
  exact ⟨_, _, h1, h2, column_hardy hε φ hc a⟩

#print axioms mixed_of_lists
#print axioms core_mixed
#print axioms column_hardy
#print axioms hardy_of_near
end
end FCP.ProjectedHardy
