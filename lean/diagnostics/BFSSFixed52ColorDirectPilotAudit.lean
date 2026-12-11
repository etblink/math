import diagnostics.BFSSFixed52ColorTemplatePilotAudit

/-! Direct comparison on exactly the same frozen masks as the template pilot. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

theorem pilot_direct_byte_zero (p : Fin 3) (m : Fin 4) :
    colorByteResidual (fun j => seedCoefficient j.val) (pilotColorA p) (pilotColorB p)
      (pilotColorMask p m) = 0 := by
  fin_cases p <;> fin_cases m <;> decide +kernel

#print axioms pilot_direct_byte_zero

attribute [local irreducible] seedCoefficient pilotColorA pilotColorB pilotColorMask
  pilotExteriorSign templateResidual colorByteResidual colorIntegerResidual

private theorem packed_color_zero_of_byte_zero (f : Occupation → ℤ)
    (a b : ColorIndex 2) (m : Occupation) (h : colorByteResidual f a b m = 0) :
    packedColorPlane a b (integerPacked f) m = 0 := by
  calc
    _ = (colorIntegerResidual f a b m : ℂ) :=
      packedColorPlane_integer_at f a b m
    _ = (colorByteResidual f a b m : ℂ) :=
      congrArg (fun z : ℤ => (z : ℂ)) (colorByteResidual_eq f a b m).symm
    _ = (0 : ℂ) := by
      rw [h, Int.cast_zero]

theorem pilot_original_packed_color_zero (p : Fin 3) (m : Fin 4) :
    packedColorPlane (pilotColorA p) (pilotColorB p)
      (integerPacked (fun j => seedCoefficient j.val)) (pilotColorMask p m) = 0 :=
  packed_color_zero_of_byte_zero (fun j => seedCoefficient j.val)
    (pilotColorA p) (pilotColorB p) (pilotColorMask p m) (pilot_direct_byte_zero p m)

#print axioms pilot_original_packed_color_zero

theorem pilot_direct_matches_template (p : Fin 3) (m : Fin 4) :
    colorByteResidual (fun j => seedCoefficient j.val) (pilotColorA p) (pilotColorB p)
      (pilotColorMask p m) =
      2 * pilotExteriorSign p m *
        templateResidual (k := 2)
          (fun j => pilotExteriorSign p j * seedCoefficient (pilotColorMask p j).val) m := by
  calc
    _ = 0 := pilot_direct_byte_zero p m
    _ = 2 * pilotExteriorSign p m * 0 := (mul_zero _).symm
    _ = _ := congrArg (fun z : ℤ => 2 * pilotExteriorSign p m * z)
      (pilot_seed_local_residual p m).symm

#print axioms pilot_direct_matches_template

end
end FCP.BFSSFixed52Independent
