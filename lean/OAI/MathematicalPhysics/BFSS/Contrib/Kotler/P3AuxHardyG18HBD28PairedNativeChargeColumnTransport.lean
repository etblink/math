import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD27PairedPhysicalClosedGraphTransport
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6H5E8AYOriginalPhysicalHilbertChargeGraphProbe

/-! Paired plane transport on the original physical Hilbert charge column. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD28
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD22 FCP.BFSSP3AuxHardyG18HBD27

set_option maxRecDepth 4096 in
/-- An ambient graph point has a witness in the actual physical Hilbert
charge domain, with its exact output in source coordinates. -/
private theorem nativeColumn_point_iff {N : ℕ}
    (M : AlgebraData N) (G : M.GaugeData) (p : FullL2 N × (SpinIndex → FullL2 N)) :
    p ∈ originalMinimalClosedGraph M G ↔
      ∃ v : (originalMinimalPhysicalHilbertChargeColumn M G).domain,
        (((v : G.physicalSpace) : FullL2 N),
          originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn M G v)) =
          p := by
  constructor
  · intro hp
    let x : G.physicalSpace := ⟨p.1, originalMinimalClosedGraph_input_physical M G hp⟩
    let e := originalMinimalHilbertOutputEquiv (N := N)
    let y := e.symm p.2
    have hy : e y = p.2 := e.apply_symm_apply p.2
    have hxy : ((x : FullL2 N), e y) ∈ originalMinimalClosedGraph M G := by
      rw [hy]
      exact hp
    have hg : (x, y) ∈ (originalMinimalPhysicalHilbertChargeColumn M G).graph := by
      rw [originalMinimalPhysicalHilbertChargeColumn_graph_eq M G]
      exact (originalMinimalPhysicalHilbertChargeGraph_mem_iff M G (x, y)).mpr hxy
    obtain ⟨v, hv, hvy⟩ :=
      (LinearPMap.mem_graph_iff (originalMinimalPhysicalHilbertChargeColumn M G)).mp hg
    exact ⟨v, Prod.ext (congrArg (fun z : G.physicalSpace => (z : FullL2 N)) hv)
      ((congrArg (fun z => e z) hvy).trans hy)⟩
  · rintro ⟨v, rfl⟩
    have hg := (originalMinimalPhysicalHilbertChargeColumn M G).mem_graph v
    rw [originalMinimalPhysicalHilbertChargeColumn_graph_eq M G] at hg
    exact (originalMinimalPhysicalHilbertChargeGraph_mem_iff M G _).mp hg

set_option maxRecDepth 4096 in
private theorem transport_nativeColumn {N : ℕ} (M : AlgebraData N) (G : M.GaugeData)
    (F : (FullL2 N × (SpinIndex → FullL2 N)) → (FullL2 N × (SpinIndex → FullL2 N)))
    (hF : ∀ {p}, p ∈ originalMinimalClosedGraph M G → F p ∈ originalMinimalClosedGraph M G)
    (u : (originalMinimalPhysicalHilbertChargeColumn M G).domain) :
    ∃ v : (originalMinimalPhysicalHilbertChargeColumn M G).domain,
      (((v : G.physicalSpace) : FullL2 N),
        originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn M G v)) =
        F (((u : G.physicalSpace) : FullL2 N),
          originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn M G u)) :=
  (nativeColumn_point_iff M G _).mp (hF ((nativeColumn_point_iff M G _).mpr ⟨u, rfl⟩))

local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData

set_option maxRecDepth 4096 in
theorem pairedPlanePushforward_nativeChargeColumn (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : (T₀).domain) :
    ∃ v : (T₀).domain,
      (((v : pairedGaugeData.physicalSpace) : FullL2 2), originalMinimalHilbertOutputEquiv (T₀ v)) =
        pairedPlaneGraphPushforward i t
          (((u : pairedGaugeData.physicalSpace) : FullL2 2), originalMinimalHilbertOutputEquiv (T₀ u)) :=
  transport_nativeColumn pairedAlgebraData pairedGaugeData (pairedPlaneGraphPushforward i t)
    (pairedPlaneGraphPushforward_mem_physicalClosedGraph i hi t) u

set_option maxRecDepth 4096 in
theorem pairedPlanePullback_nativeChargeColumn (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : (T₀).domain) :
    ∃ v : (T₀).domain,
      (((v : pairedGaugeData.physicalSpace) : FullL2 2), originalMinimalHilbertOutputEquiv (T₀ v)) =
        pairedPlaneGraphPullback i t
          (((u : pairedGaugeData.physicalSpace) : FullL2 2), originalMinimalHilbertOutputEquiv (T₀ u)) :=
  transport_nativeColumn pairedAlgebraData pairedGaugeData (pairedPlaneGraphPullback i t)
    (pairedPlaneGraphPullback_mem_physicalClosedGraph i hi t) u

#print axioms pairedPlanePushforward_nativeChargeColumn
#print axioms pairedPlanePullback_nativeChargeColumn
end
end FCP.BFSSP3AuxHardyG18HBD28
