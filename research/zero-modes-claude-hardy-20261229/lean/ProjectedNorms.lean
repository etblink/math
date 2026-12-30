import ChargeProjectors
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQE0OriginalCoreEnergy
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD40RegulatedXiTauBound

/-! LOCAL CANDIDATE, not qualified. **The charge, `Ξ` and `τ` lists in the three groups of the charge index**, for the original paired model.

For a gauge-invariant core function `f`, a real matrix `p` on the charge index and `w = (r²+ε²)⁻¹`:
* `charge_norm`: `Σ_α ‖(p Q)_α f‖² = (Σ p²) · coreForm f`, from the common square of the charges of equal norm;
* `xi_norm`: `Σ_α ‖w (p Ξ)_α f‖² = (Σ p²)/2 · ∫ w² r² ‖f‖²`;
* `tau_norm`: `Σ_α ‖w (P g τ)_α f‖² = q_g ∫ w² r² ‖f‖²` under the ninth-axis moment identity, `q = 27/1568, 1/56, 1/1568`.
`Ξ` and `τ` need no gauge invariance. The projection acts on the charge index, not on the fermions. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.ProjectedNorms
noncomputable section
open MeasureTheory Finset OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.GroupedPairing FCP.ChargeProjectors
open FCP.BFSSSU2PhysicalDomainL6G2 FCP.BFSSSU2PhysicalDomainL6G3 FCP.BFSSCSQE0
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG15OriginalTauCoefficientNormReduction FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40

/-! ### Charge. -/

theorem polarized_symmetric {N : ℕ} (M : AlgebraData N) (w : SpinIndex → ℝ) : CoreSymmetric (sourceAllSpinorCharge M w) := fun f g => by
  unfold sourceAllSpinorCharge
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, sum_inner, inner_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, M.charge_symmetric a f g]

/-- Equal squares at every point and symmetry give equal energies; the operators stay symbolic. -/
theorem energy_transport {N : ℕ} {A B Q : SourceEnd N} (hA : CoreSymmetric A) (hB : CoreSymmetric B) (f : SmoothCore N) (h : ∀ x, ((A * A) f) x = ((B * B) f) x) {r : ℝ} (hQ : B = (r : ℂ) • Q) :
    ‖coreToL2 (A f)‖ ^ 2 = r ^ 2 * ‖coreToL2 (Q f)‖ ^ 2 := by
  have h1 : A (A f) = B (B f) := DFunLike.ext _ _ h
  have h2 : inner ℂ (coreToL2 (A f)) (coreToL2 (A f)) = inner ℂ (coreToL2 (B f)) (coreToL2 (B f)) := by rw [hA f (A f), h1, ← hB f (B f)]
  have h3 : ‖coreToL2 (A f)‖ ^ 2 = ‖coreToL2 (B f)‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (coreToL2 (A f)), h2, ← norm_sq_eq_re_inner (𝕜 := ℂ) (coreToL2 (B f))]
  rw [h3, hQ, LinearMap.smul_apply, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The polarization `r` times the first basis vector. -/
def axis (r : ℝ) (b : SpinIndex) : ℝ := r * basisSpinor 0 b

theorem axis_charge {N : ℕ} (M : AlgebraData N) (r : ℝ) : sourceAllSpinorCharge M (axis r) = (r : ℂ) • M.charge 0 := by
  rw [← basisWeightedSum M.charge 0]; unfold sourceAllSpinorCharge axis
  rw [smul_sum]; exact sum_congr rfl fun b _ => by rw [smul_smul, ← Complex.ofReal_mul]

theorem axis_norm (w : SpinIndex → ℝ) : spinorSquareNorm w = spinorSquareNorm (axis √(∑ a, w a ^ 2)) := by
  have h1 := basisSpinor_norm 0
  unfold spinorSquareNorm at h1 ⊢
  simp only [axis, mul_pow]
  rw [← mul_sum, h1, mul_one, Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)]

/-- The energies of all polarizations, from equal squares and one basis energy. The data stay symbolic. -/
theorem energy_of_squares {N : ℕ} (M : AlgebraData N) (f : SmoothCore N) {e : ℝ} (he : ‖coreToL2 (M.charge 0 f)‖ ^ 2 = e)
    (h : ∀ w z, spinorSquareNorm w = spinorSquareNorm z → ∀ x, ((sourceAllSpinorCharge M w * sourceAllSpinorCharge M w) f) x = ((sourceAllSpinorCharge M z * sourceAllSpinorCharge M z) f) x) (w : SpinIndex → ℝ) :
    ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 = (∑ a, w a ^ 2) * e := by
  have k := energy_transport (polarized_symmetric M w) (polarized_symmetric M (axis √(∑ a, w a ^ 2))) f (h w _ (axis_norm w)) (axis_charge M _)
  rw [Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _), he] at k
  exact k

theorem basis_energy (f : pairedGaugeData.invariantCore) : ‖coreToL2 (pairedAlgebraData.charge 0 f.val)‖ ^ 2 = pairedAlgebraData.coreForm f.val := originalBasisEnergy 0 f

theorem squares (f : pairedGaugeData.invariantCore) (w z : SpinIndex → ℝ) (hn : spinorSquareNorm w = spinorSquareNorm z) (x : Boson 2) :
    ((sourceAllSpinorCharge pairedAlgebraData w * sourceAllSpinorCharge pairedAlgebraData w) f.val) x = ((sourceAllSpinorCharge pairedAlgebraData z * sourceAllSpinorCharge pairedAlgebraData z) f.val) x := FCP.BFSSCSQE0b0.weightedSquarePoint w z hn f x

/-- **`‖Q_w f‖² = |w|² coreForm f`** on the invariant core. -/
theorem polarized_energy (w : SpinIndex → ℝ) (f : pairedGaugeData.invariantCore) : ‖coreToL2 (sourceAllSpinorCharge pairedAlgebraData w f.val)‖ ^ 2 = (∑ a, w a ^ 2) * pairedAlgebraData.coreForm f.val :=
  energy_of_squares pairedAlgebraData f.val (basis_energy f) (squares f) w

theorem mix_charge {N : ℕ} (M : AlgebraData N) (p : Matrix SpinIndex SpinIndex ℝ) (f : SmoothCore N) (a : SpinIndex) : mix p (fun b => coreToL2 (M.charge b f)) a = coreToL2 (sourceAllSpinorCharge M (p a) f) := by
  rw [← mix_map coreToL2 p (fun b => M.charge b f) a]
  unfold mix sourceAllSpinorCharge
  rw [LinearMap.sum_apply]; rfl

/-- **The charge list in a group.** -/
theorem charge_norm (p : Matrix SpinIndex SpinIndex ℝ) (f : pairedGaugeData.invariantCore) : ∑ a, ‖mix p (fun b => coreToL2 (pairedAlgebraData.charge b f.val)) a‖ ^ 2 = (∑ a, ∑ b, p a b ^ 2) * pairedAlgebraData.coreForm f.val := by
  rw [sum_mul]
  exact sum_congr rfl fun a _ => (congrArg (fun y : FullL2 2 => ‖y‖ ^ 2) (mix_charge pairedAlgebraData p f.val a)).trans (polarized_energy (p a) f)

/-! ### Clifford-linear lists. -/

/-- A real mixture of Clifford-linear operators is Clifford-linear. -/
theorem mix_clifford {N : ℕ} (M : AlgebraData N) (p : Matrix SpinIndex SpinIndex ℝ) (Y : SpinIndex → FermionIndex N → ℝ) (v : Fermion N) (a : SpinIndex) :
    mix p (fun b => M.cliffordLinear (Y b) v) a = M.cliffordLinear (fun i => ∑ b, p a b * Y b i) v := by
  unfold mix cliffordLinear
  simp only [_root_.sum_apply, IsSMulApply.smul_apply, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_smul]; push_cast; rfl

theorem mix_clifford_norm {N : ℕ} (M : AlgebraData N) (p : Matrix SpinIndex SpinIndex ℝ) (Y : SpinIndex → FermionIndex N → ℝ) (v : Fermion N) :
    ∑ a, ‖mix p (fun b => M.cliffordLinear (Y b) v) a‖ ^ 2 = 1 / 2 * (∑ a, ∑ i, (∑ b, p a b * Y b i) ^ 2) * ‖v‖ ^ 2 := by
  simp_rw [mix_clifford, M.cliffordLinear_norm_sq]
  rw [← sum_mul, ← mul_sum]

/-- **`Ξ` at a point.** -/
theorem xi_point (M : AlgebraData 2) (p : Matrix SpinIndex SpinIndex ℝ) (x : Boson 2) (v : Fermion 2) : ∑ a, ‖mix p (fun b => originalHardyXi M b x v) a‖ ^ 2 = (∑ a, ∑ b, p a b ^ 2) / 2 * ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := mix_clifford_norm M p (fun b => M.principalCoefficients (Pi.single b 1) x) v
  refine h.trans ?_
  have e : ∀ a i, ∑ b, p a b * M.principalCoefficients (Pi.single b 1) x i = M.principalCoefficients (p a) x i := fun a i => by
    unfold principalCoefficients
    rw [Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mulVec_single_one, Matrix.col_apply]; ring
  simp_rw [e, M.principalCoefficients_sq]
  rw [← sum_mul]; ring

/-- **`τ` at a point**, in the group `g`. -/
theorem tau_point (g : Fin 3) (x : Boson 2) (v : Fermion 2) : ∑ a, ‖mix (P g) (fun b => (∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) b x) v) a‖ ^ 2 =
    (1 / 2 * ((mo g 0 : ℝ) / 112 ^ 2) * ‖x‖ ^ 2 - 1 / 2 * (((mo g 0 : ℝ) - mo g 8) / 112 ^ 2) * ∑ A : ColorIndex 2, x (8, A) ^ 2) * ‖v‖ ^ 2 := by
  simp_rw [originalHardyTau_fourPlane_sum_eq_cliffordLinear]
  rw [mix_clifford_norm]
  have e1 : ∑ a, ∑ i : FermionIndex 2, (∑ b, P g a b * ∑ t : Fin 4, FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace.originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) x i.2 b i.1) ^ 2 =
      ∑ A : ColorIndex 2, ∑ k : SpaceIndex, (mo g k : ℝ) / 112 ^ 2 * x (k, A) ^ 2 := by
    simp_rw [← Y_proj_sq g x, Fintype.sum_prod_type]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  have hk : ∀ k : SpaceIndex, (mo g k : ℝ) = mo g 0 - if k = 8 then (mo g 0 : ℝ) - mo g 8 else 0 := fun k => by
    unfold mo
    by_cases h : k = 8
    · rw [ite_eq_left h, ite_eq_left h]; simp
    · rw [ite_eq_right h, ite_eq_right h]; simp
  have hx : ‖x‖ ^ 2 = ∑ A : ColorIndex 2, ∑ k : SpaceIndex, x (k, A) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right]
    simp only [Real.norm_eq_abs, sq_abs]
  have e2 : ∑ A : ColorIndex 2, ∑ k : SpaceIndex, (mo g k : ℝ) / 112 ^ 2 * x (k, A) ^ 2 = (mo g 0 : ℝ) / 112 ^ 2 * ‖x‖ ^ 2 - ((mo g 0 : ℝ) - mo g 8) / 112 ^ 2 * ∑ A : ColorIndex 2, x (8, A) ^ 2 := by
    rw [hx, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    have e3 : ∀ k : SpaceIndex, (mo g k : ℝ) / 112 ^ 2 * x (k, A) ^ 2 = (mo g 0 : ℝ) / 112 ^ 2 * x (k, A) ^ 2 - if k = 8 then ((mo g 0 : ℝ) - mo g 8) / 112 ^ 2 * x (k, A) ^ 2 else 0 := fun k => by
      rw [hk k]; split_ifs <;> ring
    simp_rw [e3]
    rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum]
  rw [e1, e2]; ring

/-! ### Integrated norms. -/

/-- `∫ w² r² ‖f‖²`. -/
def radial (ε : ℝ) (f : SmoothCore 2) : ℝ := ∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2

theorem radial_nonneg (ε : ℝ) (f : SmoothCore 2) : 0 ≤ radial ε f := integral_nonneg fun _ => by positivity

theorem radial_le {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) : radial ε f ≤ ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := originalRegulatedRadialMoment_le hε f

/-- The norms of a mixed list of core functions, as an integral. -/
theorem mix_integral {N : ℕ} (p : Matrix SpinIndex SpinIndex ℝ) (u : SpinIndex → SmoothCore N) : ∑ a, ‖mix p (fun b => coreToL2 (u b)) a‖ ^ 2 = ∫ x, ∑ a, ‖mix p (fun b => u b x) a‖ ^ 2 := by
  have e : ∀ a x, mix p u a x = mix p (fun b => u b x) a := fun a x => by
    unfold mix; rw [_root_.sum_apply]; rfl
  simp_rw [← mix_map coreToL2 p u, coreToL2_norm_sq, ← e]
  exact (integral_finsetSum univ fun a _ => coreNormSq_integrable (mix p u a)).symm

theorem mix_weight {N : ℕ} (p : Matrix SpinIndex SpinIndex ℝ) (w : ℝ) (u : SpinIndex → Fermion N) : ∑ a, ‖mix p (fun b => (w : ℂ) • u b) a‖ ^ 2 = w ^ 2 * ∑ a, ‖mix p u a‖ ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have e : mix p (fun b => (w : ℂ) • u b) a = (w : ℂ) • mix p u a := by
    unfold mix; rw [smul_sum]; exact sum_congr rfl fun b _ => smul_comm _ _ _
  rw [e, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The `Ξ` list in a group.** -/
theorem xi_norm (M : AlgebraData 2) (p : Matrix SpinIndex SpinIndex ℝ) {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    ∑ a, ‖mix p (fun b => coreToL2 (originalRegulatedWeightedXi M hε b f)) a‖ ^ 2 = (∑ a, ∑ b, p a b ^ 2) / 2 * radial ε f := by
  rw [mix_integral, radial, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e : (fun b => originalRegulatedWeightedXi M hε b f x) = fun b => (regulatedHardyWeight ε x : ℂ) • originalHardyXi M b x (f x) := funext fun b => originalRegulatedWeightedXi_apply M hε b f x
  change ∑ a, ‖mix p (fun b => originalRegulatedWeightedXi M hε b f x) a‖ ^ 2 = _
  rw [e, mix_weight, xi_point]; ring

/-- `q_g`. -/
def q : Fin 3 → ℝ := ![27 / 1568, 1 / 56, 1 / 1568]

theorem q_eq (g : Fin 3) : q g = (8 * (mo g 0 : ℝ) + mo g 8) / (2 * 112 ^ 2 * 9) := by
  fin_cases g <;> norm_num [q, mo]

/-- **The `τ` list in a group**, under the ninth-axis moment identity. -/
theorem tau_norm (g : Fin 3) {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) (hm : OriginalRegulatedNinthAxisMoment ε f) :
    ∑ a, ‖mix (P g) (fun b => coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε b f)) a‖ ^ 2 = q g * radial ε f := by
  have cw : Continuous (regulatedHardyWeight ε) := (regulatedHardyWeight_contDiff hε).continuous
  have i1 : Integrable fun x : Boson 2 => regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2 := weighted_core_square_integrable _ ((cw.pow 2).mul (continuous_norm.pow 2)) f
  have i2 : Integrable fun x : Boson 2 => regulatedHardyWeight ε x ^ 2 * (∑ A : ColorIndex 2, x (8, A) ^ 2) * ‖f x‖ ^ 2 :=
    weighted_core_square_integrable _ ((cw.pow 2).mul (continuous_finsetSum univ fun A _ => (PiLp.continuous_apply 2 (fun _ : SpaceIndex × ColorIndex 2 => ℝ) (8, A)).pow 2)) f
  have e : ∀ x : Boson 2, ∑ a, ‖mix (P g) (fun b => originalRegulatedWeightedTau pairedAlgebraData hε b f x) a‖ ^ 2 = 1 / 2 * ((mo g 0 : ℝ) / 112 ^ 2) * (regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) -
      1 / 2 * (((mo g 0 : ℝ) - mo g 8) / 112 ^ 2) * (regulatedHardyWeight ε x ^ 2 * (∑ A : ColorIndex 2, x (8, A) ^ 2) * ‖f x‖ ^ 2) := fun x => by
    have h : (fun b => originalRegulatedWeightedTau pairedAlgebraData hε b f x) = fun b => (regulatedHardyWeight ε x : ℂ) • (∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) b x) (f x) :=
      funext fun b => by rw [← originalFourPlaneTauCore_apply]; rfl
    rw [h, mix_weight, tau_point]; ring
  rw [mix_integral]
  simp_rw [e]
  unfold OriginalRegulatedNinthAxisMoment at hm
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, hm, q_eq]
  unfold radial; ring

#print axioms polarized_energy
#print axioms charge_norm
#print axioms xi_norm
#print axioms tau_norm
end
end FCP.ProjectedNorms
