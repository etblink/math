import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorPairedSign

/-! Independent arbitrary-input consumer and exact local sign controls. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor
open scoped BigOperators

theorem paired_color_direct_controls :
    colorByteResidual (fun _ => (1 : ℤ)) 0 1 0 = 0 ∧
    colorByteResidual (fun _ => (1 : ℤ)) 0 1 3 = 0 ∧
    colorByteResidual (fun _ => (1 : ℤ)) 0 1 1 = 2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) 0 1 2 = -2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) 0 2 1 = 2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) 0 2 3 = -2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) 0 2 6 = 2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) 1 2 4 = -2 := by
  decide +kernel

#print axioms paired_color_direct_controls

theorem paired_color_reduced_controls :
    colorPairedResidual (fun _ => (1 : ℤ)) 0 1 0 = 0 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) 0 1 3 = 0 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) 0 1 1 = 2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) 0 1 2 = -2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) 0 2 1 = 2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) 0 2 3 = -2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) 0 2 6 = 2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) 1 2 4 = -2 := by
  decide +kernel

#print axioms paired_color_reduced_controls

theorem packed_color_three_planes_paired (f : Occupation → ℤ) (m : Occupation) :
    packedColorPlane (0 : Fin 3) (1 : Fin 3) (integerPacked f) m =
      (colorPairedResidual f 0 1 m : ℂ) ∧
    packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked f) m =
      (colorPairedResidual f 0 2 m : ℂ) ∧
    packedColorPlane (1 : Fin 3) (2 : Fin 3) (integerPacked f) m =
      (colorPairedResidual f 1 2 m : ℂ) :=
  ⟨packedColorPlane_paired_at f 0 1 m (by decide),
    packedColorPlane_paired_at f 0 2 m (by decide),
    packedColorPlane_paired_at f 1 2 m (by decide)⟩

#print axioms packed_color_three_planes_paired

end FCP.BFSSFixed52Independent
