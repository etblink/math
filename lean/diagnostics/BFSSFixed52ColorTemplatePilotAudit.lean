import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorResidual

/-! Source-bound pilot for the shared two-active-site template, including the nonadjacent color pair. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52
open FCP.BFSSMSYPackedMask

def pilotColorA (p : Fin 3) : Fin 3 := if p = 2 then 1 else 0
def pilotColorB (p : Fin 3) : Fin 3 := if p = 0 then 1 else 2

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

-- All concrete computation is above this boundary. Do not unfold the frozen
-- coefficient decoder or the local templates during abstract composition.
attribute [local irreducible] seedCoefficient pilotColorMask pilotExteriorSign
  pilotTemplate templateResidual

private theorem local_residual_of_scaled_template (f v : Fin (2 ^ 2) → ℤ)
    (c : ℤ) (m : Fin (2 ^ 2)) (h : ∀ j, f j = c * v j)
    (hz : templateResidual (k := 2) v m = 0) :
    templateResidual (k := 2) f m = 0 := by
  calc
    _ = templateResidual (k := 2) (fun j => c * v j) m :=
      congrArg (fun w : Fin (2 ^ 2) → ℤ => templateResidual (k := 2) w m) (funext h)
    _ = c * templateResidual (k := 2) v m :=
      templateResidual_scale (k := 2) c v m
    _ = 0 := by rw [hz, mul_zero]

theorem pilot_seed_local_residual (p : Fin 3) (m : Fin 4) :
    templateResidual (k := 2)
      (fun j => pilotExteriorSign p j * seedCoefficient (pilotColorMask p j).val) m = 0 :=
  local_residual_of_scaled_template
    (fun j => pilotExteriorSign p j * seedCoefficient (pilotColorMask p j).val)
    pilotTemplate (-42) m (pilot_seed_template_binding p) (pilot_template_zero m)

#print axioms pilot_seed_local_residual

attribute [local semireducible] templateResidual

theorem pilot_template_negative_control :
    templateResidual (k := 2) (fun m : Fin 4 => if m = 0 then 1 else 0) 1 ≠ 0 := by
  decide +kernel

#print axioms pilot_template_negative_control

end FCP.BFSSFixed52Independent
