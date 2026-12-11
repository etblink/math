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

theorem pilot_original_packed_color_zero (p : Fin 3) (m : Fin 4) :
    packedColorPlane (pilotColorA p) (pilotColorB p)
      (integerPacked (fun j => seedCoefficient j.val)) (pilotColorMask p m) = 0 := by
  calc
    _ = (colorIntegerResidual (fun j => seedCoefficient j.val) (pilotColorA p)
        (pilotColorB p) (pilotColorMask p m) : ℂ) :=
      packedColorPlane_integer_at _ _ _ _
    _ = (colorByteResidual (fun j => seedCoefficient j.val) (pilotColorA p)
        (pilotColorB p) (pilotColorMask p m) : ℂ) :=
      congrArg (fun z : ℤ => (z : ℂ)) (colorByteResidual_eq _ _ _ _).symm
    _ = 0 := by rw [pilot_direct_byte_zero, Int.cast_zero]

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
