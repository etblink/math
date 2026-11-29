import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1AOriginalWeightedRange

/-! RD1B: actual individual native charge Hardy bounds to the aggregate
reciprocal column bound of RD1A. No proof of the Hardy premise here. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSRD1B
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0
open FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2PhysicalDomainL6H5E8BC
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSCSQF1 FCP.BFSSCSQF2 FCP.BFSSRD1A
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open scoped BigOperators

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The natural-square graph supplies the second domain witness.
The graph transport is at an ambient pair, not a dependent rewrite. -/
theorem natural_square_output (A H : E →ₗ.[ℂ] E)
    (hsq : naturalComp A A = H) (u : H.domain) (x : A.domain)
    (hx : (x : E) = (u : E)) :
    ∃ w : A.domain, (w : E) = A x ∧ A w = H u := by
  have hgraph : (naturalComp A A).graph = H.graph :=
    congrArg (fun B : E →ₗ.[ℂ] E => B.graph) hsq
  have hg : ((u : E), H u) ∈ (naturalComp A A).graph := by
    rw [hgraph]
    exact H.mem_graph u
  obtain ⟨v, hv, hvH⟩ := (LinearPMap.mem_graph_iff (naturalComp A A)).mp hg
  let x' : A.domain := ⟨(v : E), naturalComp_domain_le v.property⟩
  let w : A.domain := ⟨A x', naturalComp_apply_mem v⟩
  have hx' : x' = x := Subtype.ext (hv.trans hx.symm)
  exact ⟨w, congrArg (fun d : A.domain => A d) hx',
    (naturalComp_apply v).symm.trans hvH⟩

/-- Exact sixteen-coordinate Hilbert norm bound. -/
theorem sixteen_column_bound {F : Type*} [NormedAddCommGroup F]
    (y : PiLp 2 (fun _ : Fin 16 => F)) (b : ℝ)
    (hb : ∀ a : Fin 16, ‖y a‖ ^ 2 ≤ b) :
    ‖y‖ ^ 2 ≤ 16 * b := by
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _a : Fin 16, b := Finset.sum_le_sum (fun a _ => hb a)
    _ = 16 * b := by
      norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Abstract

local notation "E₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

/-- The actual second application of a closed native charge on D(H). -/
theorem paired_charge_square_output (a : SpinIndex) (u : (H₀).domain) :
    ∃ w : (Q₀ a).domain,
      (w : E₀) = Q₀ a (pairedIndividualInput a (X₀ u)) ∧
      Q₀ a w = H₀ u :=
  natural_square_output (Q₀ a) H₀ (paired_native_common_square a) u
    (pairedIndividualInput a (X₀ u)) rfl

/-- Original bounded reciprocal on the actual native coordinate. -/
theorem paired_reciprocal_coordinate {ε : ℝ} (hε : 0 < ε)
    (u : (H₀).domain) (a : SpinIndex) :
    (originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))) a =
      originalReciprocalFullL2CLM hε
        (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) := by
  have hr := originalReciprocalHilbertOutputCLM_coordinate hε (T₀ (X₀ u)) a
  change (originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))) a =
    originalReciprocalFullL2CLM hε ((T₀ (X₀ u)) a) at hr
  have ht := paired_native_output a (X₀ u)
  change (T₀ (X₀ u)) a =
    (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) at ht
  exact hr.trans (congrArg (fun y : FullL2 2 => originalReciprocalFullL2CLM hε y) ht)

/-- Individual Hardy on genuine second-charge inputs implies the
aggregate bound at the same original Hamiltonian input. -/
theorem paired_aggregate_hardy {ε : ℝ} (hε : 0 < ε) (K : ℝ)
    (u : (H₀).domain)
    (hHardy : ∀ (a : SpinIndex) (w : (Q₀ a).domain),
      (w : E₀) = Q₀ a (pairedIndividualInput a (X₀ u)) →
      ‖originalReciprocalFullL2CLM hε ((w : E₀) : FullL2 2)‖ ^ 2 ≤
        K * ‖Q₀ a w‖ ^ 2) :
    ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤
      16 * K * ‖H₀ u‖ ^ 2 := by
  let y := originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))
  have hcol : ∀ a : SpinIndex, ‖y a‖ ^ 2 ≤ K * ‖H₀ u‖ ^ 2 := by
    intro a
    obtain ⟨w, hw, hwH⟩ := paired_charge_square_output a u
    have hR : y a = originalReciprocalFullL2CLM hε ((w : E₀) : FullL2 2) :=
      (paired_reciprocal_coordinate hε u a).trans
        (congrArg (fun x : E₀ => originalReciprocalFullL2CLM hε (x : FullL2 2)) hw.symm)
    calc
      ‖y a‖ ^ 2 = ‖originalReciprocalFullL2CLM hε ((w : E₀) : FullL2 2)‖ ^ 2 :=
        congrArg (fun x : FullL2 2 => ‖x‖ ^ 2) hR
      _ ≤ K * ‖Q₀ a w‖ ^ 2 := hHardy a w hw
      _ = K * ‖H₀ u‖ ^ 2 := congrArg (fun x : E₀ => K * ‖x‖ ^ 2) hwH
  calc
    ‖y‖ ^ 2 ≤ 16 * (K * ‖H₀ u‖ ^ 2) := sixteen_column_bound y _ hcol
    _ = 16 * K * ‖H₀ u‖ ^ 2 := by ring

#print axioms natural_square_output
#print axioms sixteen_column_bound
#print axioms paired_charge_square_output
#print axioms paired_reciprocal_coordinate
#print axioms paired_aggregate_hardy
end
end FCP.BFSSRD1B
