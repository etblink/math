import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSparseExtension
import diagnostics.BFSSFixed52ColorSectorTransportAudit

/-! Independent concrete sparse reconstruction uses the qualified AQ frame.
The four local coordinates produce two records, including explicit zero omission. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

private def sparseToyTemplate (u : Fin (2 ^ 2)) : ℤ :=
  if u.val = 0 ∨ u.val = 3 then 1 else 0

private theorem sparseToyZero (u : Fin (2 ^ 2)) :
    templateResidual (k := 2) sparseToyTemplate u = 0 := by
  fin_cases u <;> decide +kernel

private theorem sparseToyInjective : Function.Injective twoSiteFrame.embedMask := by
  intro u v h
  apply colorMask_ext
  intro i
  rw [← twoSiteFrame.qbit u i, ← twoSiteFrame.qbit v i, h]

theorem sparse_toy_exact_records :
    sectorSparseRecords twoSiteFrame 3 sparseToyTemplate = [(9, 3), (18, 3)] := by
  decide +kernel

#print axioms sparse_toy_exact_records

theorem sparse_toy_zero_controls :
    sectorExtension twoSiteFrame 3 sparseToyTemplate 10 = 0 ∧
    sectorExtension twoSiteFrame 3 sparseToyTemplate 1 = 0 ∧
    sectorExtension twoSiteFrame 3 sparseToyTemplate 18 = 3 := by
  decide +kernel

#print axioms sparse_toy_zero_controls

section
attribute [local irreducible] twoSiteFrame sparseToyTemplate sectorSparseRecords

theorem sparse_toy_global_residual (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val [(9, 3), (18, 3)]) 0 1 m = 0 := by
  have h := sectorExtension_residual_zero twoSiteFrame (by decide) sparseToyInjective
    3 sparseToyTemplate sparseToyZero m
  change colorPairedResidual
    (fun t => recordSum t.val (sectorSparseRecords twoSiteFrame 3 sparseToyTemplate)) 0 1 m = 0 at h
  rw [sparse_toy_exact_records] at h
  exact h

#print axioms sparse_toy_global_residual

theorem sparse_toy_reordered_packed_zero (m : Occupation) :
    packedColorPlane (0 : Fin 3) (1 : Fin 3)
      (integerPacked (fun t => recordSum t.val [(18, 3), (9, 3)])) m = 0 := by
  apply packedColorPlane_recordAssembly_zero
    (fun t => recordSum t.val [(18, 3), (9, 3)]) 0 1 (by decide)
    [[(9, 3), (18, 3)]] [(18, 3), (9, 3)]
  · intro r hr t
    have he : r = [(9, 3), (18, 3)] := List.mem_singleton.mp hr
    subst r
    exact sparse_toy_global_residual t
  · exact List.Perm.swap (18, 3) (9, 3) []
  · intro _
    rfl

#print axioms sparse_toy_reordered_packed_zero

end
end FCP.BFSSFixed52Independent
