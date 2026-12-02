import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD34FixedSecondChargeSpinColumn
import Mathlib.Analysis.Real.Sqrt

/-! The regulated Hardy constant and passage to original second-charge graph limits. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD35
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction

def regulatedHardyConstant : ℝ := (36 + 8 * Real.sqrt 14) / 25

theorem regulatedHardyConstant_nonneg : 0 ≤ regulatedHardyConstant := by
  unfold regulatedHardyConstant
  positivity

theorem regulatedHardyConstant_lt_rational : regulatedHardyConstant < 66 / 25 := by
  have hs : Real.sqrt (14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have h : Real.sqrt (14 : ℝ) < 15 / 4 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 4) h 2
    rw [hs] at hh
    norm_num at hh
  unfold regulatedHardyConstant
  linarith only [h]

/-- Rearrange the mixed estimate with the original tau and symbol coefficients. -/
theorem regulatedHardy_of_mixedEstimate {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hmix : 2 * a ≤ 8 * Real.sqrt (e * a / 28) + 2 * Real.sqrt (8 / 28) * a) :
    a ≤ regulatedHardyConstant * e := by
  rcases ha.eq_or_lt with hzero | hapos
  · rw [← hzero]
    exact mul_nonneg regulatedHardyConstant_nonneg he
  let d := Real.sqrt (28 : ℝ)
  let c := Real.sqrt (8 : ℝ)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = 28 := Real.sq_sqrt (by norm_num)
  have hc2 : c ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hea : 0 ≤ e * a := mul_nonneg he ha
  have henergy : Real.sqrt (e * a / 28) * d = Real.sqrt (e * a) := by
    unfold d
    rw [← Real.sqrt_mul (div_nonneg hea (by norm_num)), show e * a / 28 * 28 = e * a by ring]
  have hcutoff : Real.sqrt ((8 : ℝ) / 28) * d = c := by
    unfold d c
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (8 : ℝ) / 28),
      show (8 : ℝ) / 28 * 28 = 8 by norm_num]
  have hcutoff_term : 2 * Real.sqrt ((8 : ℝ) / 28) * a * d = 2 * a * c := by
    calc
      _ = 2 * a * (Real.sqrt ((8 : ℝ) / 28) * d) := by ring
      _ = _ := by rw [hcutoff]
  have hscaled := mul_le_mul_of_nonneg_right hmix hd
  rw [add_mul, mul_assoc (8 : ℝ), henergy, hcutoff_term] at hscaled
  have hdiff : 2 * a * (d - c) ≤ 8 * Real.sqrt (e * a) := by
    calc
      _ = 2 * a * d - 2 * a * c := by ring
      _ ≤ _ := sub_le_iff_le_add.mpr hscaled
  have hdifference : (d - c) * (d + c) = 20 := by
    calc
      _ = d ^ 2 - c ^ 2 := by ring
      _ = _ := by rw [hd2, hc2]; norm_num
  have hproduct := mul_le_mul_of_nonneg_right hdiff (add_nonneg hd hc)
  have hleft : 2 * a * (d - c) * (d + c) = 40 * a := by
    calc
      _ = 2 * a * ((d - c) * (d + c)) := by ring
      _ = _ := by rw [hdifference]; ring
  rw [hleft] at hproduct
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) ha) hproduct 2
  have hsixteen : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (4 : ℝ))]
  have hdc : d * c = 4 * Real.sqrt 14 := by
    unfold d c
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (28 : ℝ)), show (28 : ℝ) * 8 = 16 * 14 by norm_num,
      Real.sqrt_mul (by norm_num : 0 ≤ (16 : ℝ)), hsixteen]
  have hsum : (d + c) ^ 2 = 36 + 8 * Real.sqrt 14 := by
    calc
      _ = d ^ 2 + c ^ 2 + 2 * (d * c) := by ring
      _ = _ := by rw [hd2, hc2, hdc]; ring
  have hright : (8 * Real.sqrt (e * a) * (d + c)) ^ 2 =
      1600 * (regulatedHardyConstant * e * a) := by
    calc
      _ = 64 * (Real.sqrt (e * a)) ^ 2 * (d + c) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hea, hsum, regulatedHardyConstant]; ring
  rw [hright] at hsq
  have hcancel : a * a ≤ regulatedHardyConstant * e * a := by
    nlinarith only [hsq]
  by_contra! hn
  exact (not_lt_of_ge hcancel) (mul_lt_mul_of_pos_right hn hapos)

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

/-- Original invariant-core graph pairs satisfying the mixed inequality at the fixed regulator. -/
def pairedRegulatedCorePairs {ε : ℝ} (hε : 0 < ε) (a : SpinIndex) :
    Set (FullL2 2 × FullL2 2) :=
  {p | ∃ f : pairedGaugeData.invariantCore,
    (coreToL2 f.val, coreToL2 (pairedAlgebraData.charge a f.val)) = p ∧
    2 * ‖originalReciprocalFullL2CLM hε p.1‖ ^ 2 ≤
      8 * Real.sqrt (‖p.2‖ ^ 2 * ‖originalReciprocalFullL2CLM hε p.1‖ ^ 2 / 28) +
        2 * Real.sqrt (8 / 28) * ‖originalReciprocalFullL2CLM hε p.1‖ ^ 2}

/-- The bounds pass to simultaneous limits of input and charge output in the original carriers. -/
theorem pairedRegulatedHardy_graph_limit {ε : ℝ} (hε : 0 < ε) (a : SpinIndex)
    {p : FullL2 2 × FullL2 2} (hp : p ∈ closure (pairedRegulatedCorePairs hε a)) :
    ‖originalReciprocalFullL2CLM hε p.1‖ ^ 2 ≤ regulatedHardyConstant * ‖p.2‖ ^ 2 := by
  let S : Set (FullL2 2 × FullL2 2) := {q |
    ‖originalReciprocalFullL2CLM hε q.1‖ ^ 2 ≤ regulatedHardyConstant * ‖q.2‖ ^ 2}
  have hleft : Continuous (fun q : FullL2 2 × FullL2 2 =>
      ‖originalReciprocalFullL2CLM hε q.1‖ ^ 2) :=
    (((originalReciprocalFullL2CLM hε).continuous.comp continuous_fst).norm).pow 2
  have hright : Continuous (fun q : FullL2 2 × FullL2 2 =>
      regulatedHardyConstant * ‖q.2‖ ^ 2) :=
    continuous_const.mul (continuous_snd.norm.pow 2)
  have hclosed : IsClosed S := isClosed_le hleft hright
  have hsubset : pairedRegulatedCorePairs hε a ⊆ S := by
    rintro q ⟨_, _, hmix⟩
    exact regulatedHardy_of_mixedEstimate (sq_nonneg _) (sq_nonneg _) hmix
  exact (closure_minimal hsubset hclosed) hp

set_option maxHeartbeats 800000 in
-- Allow reduction of the concrete physical subspace and native charge coercions.
/-- The graph-limit estimate on the actual original second-charge domain. -/
theorem pairedSecondChargeHardy_of_core_limits {ε : ℝ} (hε : 0 < ε)
    (u : (H₀).domain) (a : SpinIndex)
    (happrox :
      ((Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2), (H₀ u : FullL2 2)) ∈
        closure (pairedRegulatedCorePairs hε a))
    (w : (Q₀ a).domain)
    (hw : (w : P₀) = Q₀ a (pairedIndividualInput a (X₀ u))) :
    ‖originalReciprocalFullL2CLM hε ((w : P₀) : FullL2 2)‖ ^ 2 ≤
      regulatedHardyConstant * ‖Q₀ a w‖ ^ 2 := by
  obtain ⟨z, hz, hzout⟩ := paired_charge_square_output a u
  have heq : w = z := Subtype.ext (hw.trans hz.symm)
  have hout : Q₀ a w = H₀ u :=
    (congrArg (fun v : (Q₀ a).domain => Q₀ a v) heq).trans hzout
  let point : FullL2 2 × FullL2 2 :=
    ((Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2), (H₀ u : FullL2 2))
  have hpoint : point ∈ closure (pairedRegulatedCorePairs hε a) := happrox
  rw [hw, hout]
  change ‖originalReciprocalFullL2CLM hε point.1‖ ^ 2 ≤
    regulatedHardyConstant * ‖point.2‖ ^ 2
  exact pairedRegulatedHardy_graph_limit hε a (p := point) hpoint

#print axioms regulatedHardyConstant_lt_rational
#print axioms regulatedHardy_of_mixedEstimate
#print axioms pairedRegulatedHardy_graph_limit
#print axioms pairedSecondChargeHardy_of_core_limits
end
end FCP.BFSSP3AuxHardyG18HBD35
