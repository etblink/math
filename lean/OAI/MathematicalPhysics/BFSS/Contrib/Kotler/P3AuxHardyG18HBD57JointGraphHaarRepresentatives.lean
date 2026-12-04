import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD55JointGraphHaarAverage

/-! Identify Haar-averaged graph pairs by their original input coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD57
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AP FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD55
open scoped BigOperators Matrix.Norms.L2Operator

private theorem sourceGraph_pair_eq_of_fst_eq {N : ℕ} (M : AlgebraData N) (G : M.GaugeData)
    {p q : FullL2 N × (SpinIndex → FullL2 N)}
    (hp : p ∈ originalMinimalClosedGraph M G) (hq : q ∈ originalMinimalClosedGraph M G)
    (h : p.1 = q.1) : p = q := by
  obtain ⟨x, z⟩ := p
  obtain ⟨y, w⟩ := q
  change x = y at h
  subst y
  exact Prod.ext rfl (M.fullClosedGraph_unique
    (originalMinimalClosedGraph_le_full M G hp) (originalMinimalClosedGraph_le_full M G hq))

private theorem sourceCore_pair_mem {N : ℕ} (M : AlgebraData N) (G : M.GaugeData)
    (f : G.invariantCore) :
    (coreToL2 f.val, M.chargeVector f.val) ∈ originalMinimalClosedGraph M G := by
  let p : FullL2 N × (SpinIndex → FullL2 N) := (coreToL2 f.val, M.chargeVector f.val)
  have hp : p ∈ originalPhysicalCoreGraphSet M G := ⟨f, rfl⟩
  change p ∈ (originalMinimalClosedGraph M G : Set (FullL2 N × (SpinIndex → FullL2 N)))
  rw [originalMinimalClosedGraph_set_eq M G]
  exact subset_closure hp

set_option maxHeartbeats 600000 in
/-- The literal original charge outputs match the averaged row for any matching invariant core. -/
theorem pairedGraphColumnAverage_eq_core_pair (η : SpinIndex → pairedGaugeData.invariantCore)
    (φ : pairedGaugeData.invariantCore) (a : SpinIndex)
    (hφ : coreToL2 φ.val = pairedSpinColumnAverage (fun b => coreToL2 (η b).val) a) :
    pairedGraphColumnAverage (fun b => (coreToL2 (η b).val, pairedAlgebraData.chargeVector (η b).val)) a =
      (coreToL2 φ.val, pairedAlgebraData.chargeVector φ.val) := by
  let p : SpinIndex → PairedGraphCarrier := fun b =>
    (coreToL2 (η b).val, pairedAlgebraData.chargeVector (η b).val)
  change pairedGraphColumnAverage p a = _
  have hp (b : SpinIndex) : p b ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :=
    sourceCore_pair_mem pairedAlgebraData pairedGaugeData (η b)
  have hfst : (pairedGraphColumnAverage p a).1 = coreToL2 φ.val :=
    (pairedGraphColumnAverage_fst p a).trans hφ.symm
  exact sourceGraph_pair_eq_of_fst_eq pairedAlgebraData pairedGaugeData
    (pairedGraphColumnAverage_mem_physicalClosedGraph p hp a)
    (sourceCore_pair_mem pairedAlgebraData pairedGaugeData φ) hfst

set_option maxHeartbeats 600000 in
/-- Fixing the original input under spin-column averaging fixes its entire graph pair. -/
theorem pairedGraphColumnAverage_eq_self_of_input_intertwines (p : SpinIndex → PairedGraphCarrier)
    (hp : ∀ b, p b ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData)
    (h : ∀ (g : PairedRotationGroup) (a : SpinIndex),
      pairedRotationAction g (p a).1 =
        ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) • (p b).1)
    (a : SpinIndex) : pairedGraphColumnAverage p a = p a := by
  have hfst : (pairedGraphColumnAverage p a).1 = (p a).1 :=
    (pairedGraphColumnAverage_fst p a).trans
      (pairedSpinColumnAverage_eq_self (fun b => (p b).1) h a)
  exact sourceGraph_pair_eq_of_fst_eq pairedAlgebraData pairedGaugeData
    (pairedGraphColumnAverage_mem_physicalClosedGraph p hp a) (hp a) hfst

#print axioms pairedGraphColumnAverage_eq_core_pair
#print axioms pairedGraphColumnAverage_eq_self_of_input_intertwines
end
end FCP.BFSSP3AuxHardyG18HBD57
