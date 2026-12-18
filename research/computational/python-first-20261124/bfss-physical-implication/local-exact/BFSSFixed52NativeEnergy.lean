import diagnostics.Fixed52ExchangeChunks.WeakPairing

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52NativeEnergy
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSLOC5 FCP.BFSSICDB0 FCP.BFSSICDC0
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSFixed52Independent FCP.BFSSFixed52DomainAdapter FCP.BFSSFixed52WeakPairing
open MeasureTheory
open scoped BigOperators

/-- The invariant-core graph is contained in the original full-core graph. -/
theorem individual_graph_le_ambient {N : ℕ} (M : AlgebraData N) (G : M.GaugeData)
    (a : SpinIndex) :
    originalIndividualClosedGraph M G a ⊆ closure (Set.range (fun f : SmoothCore N =>
      (coreToL2 f, coreToL2 (M.charge a f)))) := by
  unfold originalIndividualClosedGraph
  apply closure_mono
  rintro p ⟨f, rfl⟩
  exact ⟨f.val, rfl⟩

/-- Uniqueness of a Hilbert vector from pairings on the dense original test core. -/
theorem core_pairing_unique {N : ℕ} (v w : FullL2 N)
    (h : ∀ f : SmoothCore N, inner ℂ (coreToL2 f) v = inner ℂ (coreToL2 f) w) :
    v = w := by
  let S : Set (FullL2 N) := {z | inner ℂ z (v - w) = 0}
  have hc : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hs : Set.range (coreToL2 (N := N)) ⊆ S := by
    rintro z ⟨f, rfl⟩
    change inner ℂ (coreToL2 f) (v - w) = 0
    rw [inner_sub_right, h f, sub_self]
  have hd : v - w ∈ closure (Set.range (coreToL2 (N := N))) :=
    coreToL2_dense (v - w)
  have hz : inner ℂ (v - w) (v - w) = 0 := closure_minimal hs hc hd
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem individual_graph_weak_output_unique {N : ℕ} (M : AlgebraData N)
    (G : M.GaugeData) (a : SpinIndex) (u v w : FullL2 N)
    (hp : (u,v) ∈ originalIndividualClosedGraph M G a)
    (hw : ∀ f : SmoothCore N, inner ℂ (coreToL2 (M.charge a f)) u =
      inner ℂ (coreToL2 f) w) :
    v = w := by
  have hv := (closed_graph_iff_hilbert_pairing M a u v).mp
    (individual_graph_le_ambient M G a hp)
  exact core_pairing_unique v w (fun f => (hv f).symm.trans (hw f))

/-- The native column graph point induces the original joint source graph point. -/
theorem native_column_point {N : ℕ} (M : AlgebraData N) (G : M.GaugeData)
    (u : (originalMinimalPhysicalHilbertChargeColumn M G).domain) :
    (((u : G.physicalSpace) : FullL2 N),
      originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn M G u))
        ∈ originalMinimalClosedGraph M G := by
  have hp := (originalMinimalPhysicalHilbertChargeColumn M G).mem_graph u
  rw [originalMinimalPhysicalHilbertChargeColumn_graph_eq M G] at hp
  exact (originalMinimalPhysicalHilbertChargeGraph_mem_iff M G _).mp hp

/-- Match each native component with its ambient weak output, without assuming
that the output is physical or replacing the source operator. -/
theorem native_component_weak_output {N : ℕ} (M : AlgebraData N)
    (G : M.GaugeData) (a : SpinIndex)
    (hn : ∀ (f : G.invariantCore) (b : SpinIndex),
      ‖coreToL2 (M.charge b f.val)‖ = ‖coreToL2 (M.charge a f.val)‖)
    (u : (originalMinimalPhysicalHilbertChargeColumn M G).domain)
    (w : FullL2 N)
    (hw : ∀ f : SmoothCore N, inner ℂ (coreToL2 (M.charge a f))
      ((u : G.physicalSpace) : FullL2 N) = inner ℂ (coreToL2 f) w) :
    originalMinimalPhysicalHilbertChargeColumn M G u a = w := by
  let y := originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn M G u)
  have hp : (((u : G.physicalSpace) : FullL2 N), y) ∈ originalMinimalClosedGraph M G :=
    native_column_point M G u
  have hi := (source_component_graph_iff M G a hn
    ((u : G.physicalSpace) : FullL2 N) (y a)).mpr ⟨y,hp,rfl⟩
  exact individual_graph_weak_output_unique M G a _ _ w hi hw

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial normalizedFixed52HilbertTrial

def originalNativeInput :
    (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain :=
  ⟨originalPhysicalTrial, original_fixed52_native_domain⟩

def normalizedNativeInput :
    (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain :=
  ⟨normalizedPhysicalTrial, normalized_fixed52_native_domain⟩

theorem original_native_component (a : SpinIndex) :
    originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
      originalNativeInput a = fixed52ChargeL2 a :=
  native_component_weak_output pairedAlgebraData pairedGaugeData a
    (fun f b => paired_core_charge_norm a b f)
    originalNativeInput (fixed52ChargeL2 a) (original_fixed52_hilbert_weak_pair a)

theorem normalized_native_component (a : SpinIndex) :
    originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
      normalizedNativeInput a = normalizedFixed52ChargeL2 a :=
  native_component_weak_output pairedAlgebraData pairedGaugeData a
    (fun f b => paired_core_charge_norm a b f)
    normalizedNativeInput (normalizedFixed52ChargeL2 a) (normalized_fixed52_hilbert_weak_pair a)

def normalizedNativeEnergy : ℝ :=
  (1 / 16 : ℝ) * ‖originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData
    pairedGaugeData normalizedNativeInput‖ ^ 2

theorem normalized_native_energy_sum :
    normalizedNativeEnergy = (1 / 16 : ℝ) * ∑ a : SpinIndex, ‖normalizedFixed52ChargeL2 a‖ ^ 2 := by
  unfold normalizedNativeEnergy
  rw [PiLp.norm_sq_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl (fun a _ =>
    congrArg (fun v : FullL2 2 => ‖v‖ ^ 2) (normalized_native_component a))

private theorem scaled_energy_sum {N : ℕ} (v : FullL2 N) (q : SpinIndex → FullL2 N) :
    (1 / 16 : ℝ) * ∑ a : SpinIndex, ‖‖v‖⁻¹ • q a‖ ^ 2 =
      ((1 / 16 : ℝ) * ∑ a : SpinIndex, ‖q a‖ ^ 2) / ‖v‖ ^ 2 := by
  simp only [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), mul_pow, inv_pow,
    ← Finset.mul_sum, div_eq_mul_inv]
  ring

theorem normalized_native_energy_quotient :
    normalizedNativeEnergy =
      ((1 / 16 : ℝ) * ∑ a : SpinIndex, ‖fixed52ChargeL2 a‖ ^ 2) /
        ‖originalFixed52HilbertTrial‖ ^ 2 := by
  rw [normalized_native_energy_sum]
  unfold normalizedFixed52ChargeL2
  exact scaled_energy_sum originalFixed52HilbertTrial fixed52ChargeL2

#print axioms individual_graph_le_ambient
#print axioms core_pairing_unique
#print axioms individual_graph_weak_output_unique
#print axioms native_column_point
#print axioms native_component_weak_output
#print axioms original_native_component
#print axioms normalized_native_component
#print axioms normalized_native_energy_sum
#print axioms normalized_native_energy_quotient

end
end FCP.BFSSFixed52NativeEnergy
