import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorPairedSign

/-! Independent arbitrary-input consumer and exact local sign controls. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor
open scoped BigOperators

private theorem direct_control_0 :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 0 = 0 := by
  decide +kernel

private theorem direct_control_1 :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 3 = 0 := by
  decide +kernel

private theorem direct_control_2 :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 1 = 2 := by
  decide +kernel

private theorem direct_control_3 :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 2 = (-2) := by
  decide +kernel

private theorem direct_control_4 :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 1 = 2 := by
  decide +kernel

private theorem direct_control_5 :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 3 = (-2) := by
  decide +kernel

private theorem direct_control_6 :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 6 = 2 := by
  decide +kernel

private theorem direct_control_7 :
    colorByteResidual (fun _ => (1 : ℤ)) (1 : Fin 3) (2 : Fin 3) 4 = (-2) := by
  decide +kernel

theorem paired_color_direct_controls :
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 0 = 0 ∧
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 3 = 0 ∧
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 1 = 2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 2 = (-2) ∧
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 1 = 2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 3 = (-2) ∧
    colorByteResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 6 = 2 ∧
    colorByteResidual (fun _ => (1 : ℤ)) (1 : Fin 3) (2 : Fin 3) 4 = (-2) :=
  ⟨direct_control_0, direct_control_1, direct_control_2, direct_control_3, direct_control_4, direct_control_5, direct_control_6, direct_control_7⟩

#print axioms paired_color_direct_controls

private theorem reduced_control_0 :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 0 = 0 := by
  decide +kernel

private theorem reduced_control_1 :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 3 = 0 := by
  decide +kernel

private theorem reduced_control_2 :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 1 = 2 := by
  decide +kernel

private theorem reduced_control_3 :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 2 = (-2) := by
  decide +kernel

private theorem reduced_control_4 :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 1 = 2 := by
  decide +kernel

private theorem reduced_control_5 :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 3 = (-2) := by
  decide +kernel

private theorem reduced_control_6 :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 6 = 2 := by
  decide +kernel

private theorem reduced_control_7 :
    colorPairedResidual (fun _ => (1 : ℤ)) (1 : Fin 3) (2 : Fin 3) 4 = (-2) := by
  decide +kernel

theorem paired_color_reduced_controls :
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 0 = 0 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 3 = 0 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 1 = 2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (1 : Fin 3) 2 = (-2) ∧
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 1 = 2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 3 = (-2) ∧
    colorPairedResidual (fun _ => (1 : ℤ)) (0 : Fin 3) (2 : Fin 3) 6 = 2 ∧
    colorPairedResidual (fun _ => (1 : ℤ)) (1 : Fin 3) (2 : Fin 3) 4 = (-2) :=
  ⟨reduced_control_0, reduced_control_1, reduced_control_2, reduced_control_3, reduced_control_4, reduced_control_5, reduced_control_6, reduced_control_7⟩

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
