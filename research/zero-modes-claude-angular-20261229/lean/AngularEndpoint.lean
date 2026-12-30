import AngularHardy
import ProjectedEndpoint

/-! LOCAL CANDIDATE, not qualified. **The weighted existence criterion with constant `7/3`.**

`ColumnBound κ` is the regulated estimate with constant `κ` on every gauge-invariant covariant smooth column. The transfer to the original second-charge graph, the aggregate estimate, and the two endpoints are proved for any `κ ≥ 0` with this property,
so a later constant needs no new transfer. `AngularHardy.column_hardy'` gives `κ = 7/3`.
The endpoints are conditional on a trial. No trial is evaluated or bound here. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.AngularEndpoint
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.ProjectedHardy
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD58Independent FCP.BFSSP3AuxHardyG18HBD68E

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

attribute [local irreducible] pairedAlgebraData pairedGaugeData originalReciprocalFullL2CLM pairedRotationHaarProjection

/-- The regulated estimate with constant `κ` on the columns. -/
structure ColumnBound (κ : ℝ) : Prop where
  bound : ∀ (ε : ℝ) (hε : 0 < ε) (φ : SpinIndex → pairedGaugeData.invariantCore), PairedSmoothColumnIntertwines (fun b => (φ b).val) → ∀ a : SpinIndex,
    ‖originalReciprocalFullL2CLM hε (coreToL2 (φ a).val)‖ ^ 2 ≤ κ * ‖coreToL2 (pairedAlgebraData.charge a (φ a).val)‖ ^ 2

theorem raise {x s κ κ' : ℝ} (h : x ≤ κ * s ^ 2) (hκ : κ ≤ κ') : x ≤ κ' * s ^ 2 := h.trans (mul_le_mul_of_nonneg_right hκ (sq_nonneg s))

/-- **The new constant.** -/
theorem column_bound : ColumnBound (7 / 3) := ⟨fun _ hε φ hc a => raise (AngularHardy.column_hardy' hε φ hc a) AngularScalar.K_lt.le⟩

/-- **Limits in the graph** of the original charge, for any constant. -/
theorem near_bound {κ : ℝ} (hκ : ColumnBound κ) {ε : ℝ} (hε : 0 < ε) (a : SpinIndex) (x y : FullL2 2) (near : ∀ δ : ℝ, 0 < δ → ∃ φ : SpinIndex → pairedGaugeData.invariantCore, PairedSmoothColumnIntertwines (fun b => (φ b).val) ∧
      dist (coreToL2 (φ a).val) x < δ ∧ dist (coreToL2 (pairedAlgebraData.charge a (φ a).val)) y < δ) : ‖originalReciprocalFullL2CLM hε x‖ ^ 2 ≤ κ * ‖y‖ ^ 2 := by
  apply bound_of_near _ (originalReciprocalFullL2CLM hε).continuous _ x y
  intro δ hδ
  obtain ⟨φ, hc, h1, h2⟩ := near δ hδ
  exact ⟨_, _, h1, h2, hκ.bound ε hε φ hc a⟩

/-- **The original second-charge graph**, for any constant. -/
theorem second_charge {κ : ℝ} (hκ : ColumnBound κ) {ε : ℝ} (hε : 0 < ε) (u : (H₀).domain) (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2)) (a : SpinIndex) (w : (Q₀ a).domain)
    (hw : (w : P₀) = Q₀ a (pairedIndividualInput a (X₀ u))) : ‖originalReciprocalFullL2CLM hε ((w : P₀) : FullL2 2)‖ ^ 2 ≤ κ * ‖Q₀ a w‖ ^ 2 := by
  let x : P₀ := Q₀ a (pairedIndividualInput a (X₀ u))
  let y : P₀ := H₀ u
  have hxy : ‖originalReciprocalFullL2CLM hε (x : FullL2 2)‖ ^ 2 ≤ κ * ‖(y : FullL2 2)‖ ^ 2 := by
    apply near_bound hκ hε a
    intro δ hδ
    obtain ⟨φ, _, _, hc, hin, _, hdiag⟩ := original_fixed_second_charge_smooth_covariant_graph_near u hu hδ
    exact ⟨φ, hc, hin a, hdiag a⟩
  obtain ⟨z, hz, hzout⟩ := paired_charge_square_output a u
  have heq : w = z := Subtype.ext (hw.trans hz.symm)
  have hout : Q₀ a w = y := (congrArg (fun v : (Q₀ a).domain => Q₀ a v) heq).trans hzout
  exact ProjectedEndpoint.submodule_bound P₀ (originalReciprocalFullL2CLM hε) κ hw hout hxy

/-- **The aggregate estimate**, for any constant. -/
theorem aggregate {κ : ℝ} (hκ : ColumnBound κ) {ε : ℝ} (hε : 0 < ε) (u : (H₀).domain) (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2)) :
    ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤ 16 * κ * ‖H₀ u‖ ^ 2 := paired_aggregate_hardy hε κ u (second_charge hκ hε u hu)

/-- **The weighted existence endpoint**, for any constant, conditional on the trial. -/
theorem kernel_of_trial {κ : ℝ} (hκ : ColumnBound κ) (h0 : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1) (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : P₀), z) ∈ (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph) (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ 1 - κ * (‖z‖ ^ 2 / 16) ≤ ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := pairedPhysicalHaarProjection_properties
  refine original_kernel_of_weighted_hardy pairedAlgebraData pairedGaugeData hε t ht z hz pairedPhysicalHaarProjection (Subtype.ext ((pairedPhysicalHaarProjection_coe (t : P₀)).trans hfix)) h1 h2 h3
    pairedPhysicalHaarProjection_reducesHamiltonian κ h0 fun u hu => ?_
  exact aggregate hκ hε u ((pairedPhysicalHaarProjection_coe (u : P₀)).symm.trans (congrArg (fun x : P₀ => (x : FullL2 2)) hu))

/-- A strict gap at `ε = 0` survives at some `ε > 0`, whatever `E` is. -/
theorem small_regulator {κ A M : ℝ} (E : ℝ) (hM : 0 < M) (h : κ * A < M) : ∃ ε : ℝ, 0 < ε ∧ κ * ((A + ε ^ 2 * E) / M) < 1 := by
  have hc : Filter.Tendsto (fun ε : ℝ => κ * ((A + ε ^ 2 * E) / M)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (κ * ((A + 0 ^ 2 * E) / M))) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h0 : κ * ((A + 0 ^ 2 * E) / M) < 1 := by rw [zero_pow two_ne_zero, zero_mul, add_zero, mul_div_assoc', div_lt_one hM]; exact h
  obtain ⟨ε, h1, h2⟩ := ((hc.eventually (gt_mem_nhds h0)).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

theorem kernel_of_strict {κ : ℝ} (hκ : ColumnBound κ) (h0 : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1) (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : P₀), z) ∈ (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph) (h : κ * (‖z‖ ^ 2 / 16) < 1) : ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 :=
  (kernel_of_trial hκ h0 hε t ht z hz hfix).imp fun _ hk => ⟨hk.1, ProjectedEndpoint.ne_zero_of_floor h hk.2⟩

/-- **The criterion without a regulator**, for any constant: `κ A < M`. -/
theorem kernel_of_ratio {κ : ℝ} (hκ : ColumnBound κ) (h0 : 0 ≤ κ) (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1) (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) {A E M : ℝ} (hM : 0 < M)
    (hz : ∀ (ε : ℝ) (hε : 0 < ε), ∃ z, ((t : P₀), z) ∈ (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph ∧ ‖z‖ ^ 2 / 16 = (A + ε ^ 2 * E) / M) (h : κ * A < M) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 :=
  (small_regulator E hM h).elim fun ε h1 => (hz ε h1.1).elim fun z h2 => kernel_of_strict hκ h0 h1.1 t ht hfix z h2.1 (lt_of_eq_of_lt (congrArg (fun s : ℝ => κ * s) h2.2) h1.2)

/-- **`7 A < 3 M` gives a nonzero kernel vector of the original Hamiltonian**, conditional on the trial data. `E` needs no evaluation. -/
theorem kernel_of_seven_thirds (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1) (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) {A E M : ℝ} (hM : 0 < M)
    (hz : ∀ (ε : ℝ) (hε : 0 < ε), ∃ z, ((t : P₀), z) ∈ (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph ∧ ‖z‖ ^ 2 / 16 = (A + ε ^ 2 * E) / M) (h : 7 * A < 3 * M) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 :=
  kernel_of_ratio column_bound (by norm_num) t ht hfix hM hz (by linarith)

#print axioms column_bound
#print axioms second_charge
#print axioms aggregate
#print axioms kernel_of_trial
#print axioms kernel_of_ratio
#print axioms kernel_of_seven_thirds
end
end FCP.AngularEndpoint
