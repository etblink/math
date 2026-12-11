import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorResidual

/-! Source-bound pilot for the shared two-active-site template, including the nonadjacent color pair. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52
open FCP.BFSSMSYPackedMask

def pilotColorA (p : Fin 3) : ColorIndex 2 := if p = 2 then 1 else 0
def pilotColorB (p : Fin 3) : ColorIndex 2 := if p = 0 then 1 else 2

def pilotColorMask (p : Fin 3) (m : Fin 4) : Occupation :=
  if p = 0 then
    if m = 0 then 39168 else if m = 1 then 43264 else if m = 2 then 71936 else 76032
  else if p = 1 then
    if m = 0 then 113472 else if m = 1 then 125760 else if m = 2 then 211776 else 224064
  else
    if m = 0 then 38016 else if m = 1 then 38144 else if m = 2 then 39040 else 39168

def pilotExteriorSign (p : Fin 3) (m : Fin 4) : ℤ :=
  if p = 1 ∧ (m = 1 ∨ m = 2) then -1 else 1

def pilotTemplate (m : Fin 4) : ℤ := if m = 0 ∨ m = 3 then 1 else 0

theorem pilot_template_zero (m : Fin 4) : templateResidual (k := 2) pilotTemplate m = 0 := by
  fin_cases m <;> decide +kernel

#print axioms pilot_template_zero

theorem pilot_seed_template_binding (p : Fin 3) (m : Fin 4) :
    pilotExteriorSign p m * seedCoefficient (pilotColorMask p m).val =
      (-42 : ℤ) * pilotTemplate m := by
  fin_cases p <;> fin_cases m <;> decide +kernel

#print axioms pilot_seed_template_binding

theorem pilot_seed_local_residual (p : Fin 3) (m : Fin 4) :
    templateResidual (k := 2)
      (fun j => pilotExteriorSign p j * seedCoefficient (pilotColorMask p j).val) m = 0 := by
  have he : (fun j => pilotExteriorSign p j * seedCoefficient (pilotColorMask p j).val) =
      (fun j => (-42 : ℤ) * pilotTemplate j) := funext (pilot_seed_template_binding p)
  rw [he, templateResidual_scale, pilot_template_zero, mul_zero]

#print axioms pilot_seed_local_residual

theorem pilot_template_negative_control :
    templateResidual (k := 2) (fun m : Fin 4 => if m = 0 then 1 else 0) 1 ≠ 0 := by
  decide +kernel

#print axioms pilot_template_negative_control

end FCP.BFSSFixed52Independent
