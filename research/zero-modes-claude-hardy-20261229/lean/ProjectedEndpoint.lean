import ProjectedHardy
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68EWeightedRangeEndpoint
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1BOriginalIndividualHardy
import diagnostics.P3AuxHardyG18HBD58OriginalFixedSecondChargeSmoothColumnsAudit

/-! LOCAL CANDIDATE, not qualified. **The weighted existence criterion with constant `47/20`.**

`second_charge`, `aggregate`: the estimate on `Q_α (Q_α u)` and on the whole charge column, for rotation-fixed `u` in the original Hamiltonian domain.
`kernel_of_trial`: a normalized rotation-fixed trial with weighted charge output `z` gives `k`, `H₀ k = 0`, `1 − (47/20)(‖z‖²/16) ≤ ‖k‖²`. `kernel_of_weighted_ratio`: the form without a regulator, `47 A < 20 M ⇒ ker H₀ ≠ 0`.
Both are conditional on the trial. No trial is evaluated here. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.ProjectedEndpoint
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.GroupedPairing FCP.ProjectedHardy
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD58Independent FCP.BFSSP3AuxHardyG18HBD68E

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

theorem submodule_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : Submodule ℂ E) (R : E → E) (K : ℝ) {x x' y y' : N} (hx : x' = x) (hy : y' = y) (h : ‖R (x : E)‖ ^ 2 ≤ K * ‖(y : E)‖ ^ 2) :
    ‖R (x' : E)‖ ^ 2 ≤ K * ‖y'‖ ^ 2 := by rw [hx, hy]; exact h

attribute [local irreducible] pairedAlgebraData pairedGaugeData originalReciprocalFullL2CLM pairedRotationHaarProjection

/-- **The estimate on the original second-charge graph.** -/
theorem second_charge {ε : ℝ} (hε : 0 < ε) (u : (H₀).domain) (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2)) (a : SpinIndex) (w : (Q₀ a).domain)
    (hw : (w : P₀) = Q₀ a (pairedIndividualInput a (X₀ u))) : ‖originalReciprocalFullL2CLM hε ((w : P₀) : FullL2 2)‖ ^ 2 ≤ C * ‖Q₀ a w‖ ^ 2 := by
  let x : P₀ := Q₀ a (pairedIndividualInput a (X₀ u))
  let y : P₀ := H₀ u
  have hxy : ‖originalReciprocalFullL2CLM hε (x : FullL2 2)‖ ^ 2 ≤ C * ‖(y : FullL2 2)‖ ^ 2 := by
    apply hardy_of_near hε a
    intro δ hδ
    obtain ⟨φ, _, _, hc, hin, _, hdiag⟩ := original_fixed_second_charge_smooth_covariant_graph_near u hu hδ
    exact ⟨φ, hc, hin a, hdiag a⟩
  obtain ⟨z, hz, hzout⟩ := paired_charge_square_output a u
  have heq : w = z := Subtype.ext (hw.trans hz.symm)
  have hout : Q₀ a w = y := (congrArg (fun v : (Q₀ a).domain => Q₀ a v) heq).trans hzout
  exact submodule_bound P₀ (originalReciprocalFullL2CLM hε) C hw hout hxy

/-- **The estimate on the whole charge column**, with the rational constant. -/
theorem aggregate {ε : ℝ} (hε : 0 < ε) (u : (H₀).domain) (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2)) :
    ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤ 16 * (47 / 20) * ‖H₀ u‖ ^ 2 :=
  (paired_aggregate_hardy hε C u (second_charge hε u hu)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C_lt.le (by norm_num)) (sq_nonneg _))

/-- **The weighted existence endpoint with constant `47/20`**, conditional on the trial. -/
theorem kernel_of_trial {ε : ℝ} (hε : 0 < ε) (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1) (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : P₀), z) ∈ (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph) (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ 1 - 47 / 20 * (‖z‖ ^ 2 / 16) ≤ ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := pairedPhysicalHaarProjection_properties
  refine original_kernel_of_weighted_hardy pairedAlgebraData pairedGaugeData hε t ht z hz pairedPhysicalHaarProjection (Subtype.ext ((pairedPhysicalHaarProjection_coe (t : P₀)).trans hfix)) h1 h2 h3
    pairedPhysicalHaarProjection_reducesHamiltonian (47 / 20) (by norm_num) fun u hu => ?_
  exact aggregate hε u ((pairedPhysicalHaarProjection_coe (u : P₀)).symm.trans (congrArg (fun x : P₀ => (x : FullL2 2)) hu))

/-- A strict gap at `ε = 0` survives at some `ε > 0`, whatever `E` is. -/
theorem small_regulator {A M : ℝ} (E : ℝ) (hM : 0 < M) (h : 47 * A < 20 * M) : ∃ ε : ℝ, 0 < ε ∧ 47 / 20 * ((A + ε ^ 2 * E) / M) < 1 := by
  have hc : Filter.Tendsto (fun ε : ℝ => 47 / 20 * ((A + ε ^ 2 * E) / M)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (47 / 20 * ((A + 0 ^ 2 * E) / M))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h0 : 47 / 20 * ((A + 0 ^ 2 * E) / M) < 1 := by
    rw [zero_pow two_ne_zero, zero_mul, add_zero, mul_div_assoc', div_lt_one hM]; linarith
  obtain ⟨ε, h1, h2⟩ := ((hc.eventually (gt_mem_nhds h0)).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

theorem ne_zero_of_floor {E : Type*} [NormedAddCommGroup E] {k : E} {s : ℝ} (h1 : s < 1) (h : 1 - s ≤ ‖k‖ ^ 2) : k ≠ 0 := fun h0 => by
  rw [h0, norm_zero, zero_pow two_ne_zero] at h; linarith

/-- A trial with `(47/20)(‖z‖²/16) < 1` gives a nonzero kernel vector. -/
theorem kernel_of_strict {ε : ℝ} (hε : 0 < ε) (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1) (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : P₀), z) ∈ (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph) (h : 47 / 20 * (‖z‖ ^ 2 / 16) < 1) : ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 :=
  (kernel_of_trial hε t ht z hz hfix).imp fun _ hk => ⟨hk.1, ne_zero_of_floor h hk.2⟩

/-- **The criterion without a regulator.** Let the normalized rotation-fixed trial `t` have, for every `ε > 0`, a weighted output with `‖z‖²/16 = (A + ε² E)/M`. If `47 A < 20 M`, the original Hamiltonian has a nonzero kernel vector. `E` needs no evaluation. -/
theorem kernel_of_weighted_ratio (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1) (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) {A E M : ℝ} (hM : 0 < M)
    (hz : ∀ (ε : ℝ) (hε : 0 < ε), ∃ z, ((t : P₀), z) ∈ (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph ∧ ‖z‖ ^ 2 / 16 = (A + ε ^ 2 * E) / M) (h : 47 * A < 20 * M) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 :=
  (small_regulator E hM h).elim fun ε h1 => (hz ε h1.1).elim fun z h2 => kernel_of_strict h1.1 t ht hfix z h2.1 (lt_of_eq_of_lt (congrArg (fun s : ℝ => 47 / 20 * s) h2.2) h1.2)

#print axioms second_charge
#print axioms aggregate
#print axioms kernel_of_trial
#print axioms kernel_of_weighted_ratio
end
end FCP.ProjectedEndpoint
