import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSectorTransport

/-! Concrete controls for the abstract frame interface. Neither the frozen
seed nor any assumed global coverage enters these controls. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor
open scoped BigOperators

private def oneSite : Fin 1 ↪ Fin 8 :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

def adjacentFrame : ColorSector 1 0 1 where
  site := oneSite
  embedMask := fun u => if u.val = 0 then 1 else 2
  spectator := fun _ => false
  active := by decide +kernel
  qbit := by decide +kernel
  predecessor := by decide +kernel
  spectator_eq := by decide +kernel

def nonadjacentFrame : ColorSector 1 0 2 where
  site := oneSite
  embedMask := fun u => if u.val = 0 then 3 else 6
  spectator := fun _ => true
  active := by decide +kernel
  qbit := by decide +kernel
  predecessor := by decide +kernel
  spectator_eq := by decide +kernel

def emptyFrame : ColorSector 0 1 2 where
  site := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  embedMask := fun _ => 0
  spectator := Fin.elim0
  active := by decide +kernel
  qbit := by decide +kernel
  predecessor := by decide +kernel
  spectator_eq := by decide +kernel

private theorem adjacent_local (u : Fin (2 ^ 1)) :
    2 * sectorTwist adjacentFrame.spectator u *
      templateResidual (k := 1) (sectorVector adjacentFrame (fun _ => 1)) u =
        if u.val = 0 then 2 else -2 := by
  fin_cases u <;> decide +kernel

private theorem nonadjacent_local (u : Fin (2 ^ 1)) :
    2 * sectorTwist nonadjacentFrame.spectator u *
      templateResidual (k := 1) (sectorVector nonadjacentFrame (fun _ => 1)) u =
        if u.val = 0 then -2 else 2 := by
  fin_cases u <;> decide +kernel

theorem sector_adjacent_control (u : Fin (2 ^ 1)) :
    colorPairedResidual (fun _ => 1) 0 1 (adjacentFrame.embedMask u) =
      if u.val = 0 then 2 else -2 :=
  (colorPairedResidual_sector adjacentFrame (fun _ => 1) u).trans (adjacent_local u)

#print axioms sector_adjacent_control

theorem sector_nonadjacent_control (u : Fin (2 ^ 1)) :
    colorPairedResidual (fun _ => 1) 0 2 (nonadjacentFrame.embedMask u) =
      if u.val = 0 then -2 else 2 :=
  (colorPairedResidual_sector nonadjacentFrame (fun _ => 1) u).trans
    (nonadjacent_local u)

#print axioms sector_nonadjacent_control

theorem sector_empty_control (f : Occupation → ℤ) (u : Fin (2 ^ 0)) :
    packedColorPlane (1 : Fin 3) (2 : Fin 3) (integerPacked f) (emptyFrame.embedMask u) = 0 := by
  rw [packedColorPlane_sector_at emptyFrame f u (by decide)]
  simp [templateResidual]

#print axioms sector_empty_control

private def twoSites : Fin 2 ↪ Fin 8 :=
  ⟨fun i => ⟨i.val, by have hi := i.isLt; omega⟩,
    fun _ _ h => Fin.ext (congrArg (fun i : Fin 8 => i.val) h)⟩

def twoSiteFrame : ColorSector 2 0 1 where
  site := twoSites
  embedMask := fun u =>
    if u.val = 0 then 9 else if u.val = 1 then 10 else if u.val = 2 then 17 else 18
  spectator := fun _ => false
  active := by decide +kernel
  qbit := by decide +kernel
  predecessor := by decide +kernel
  spectator_eq := by decide +kernel

private def toyTemplate (u : Fin (2 ^ 2)) : ℤ :=
  if u.val = 0 ∨ u.val = 3 then 1 else 0

private def toyCoeff (m : Occupation) : ℤ :=
  if m.val = 9 ∨ m.val = 18 then 3 else 0

private theorem toyBind (u : Fin (2 ^ 2)) :
    sectorVector twoSiteFrame toyCoeff u = 3 * toyTemplate u := by
  fin_cases u <;> decide +kernel

private theorem toyZero (u : Fin (2 ^ 2)) :
    templateResidual (k := 2) toyTemplate u = 0 := by
  fin_cases u <;> decide +kernel

section
attribute [local irreducible] twoSiteFrame toyCoeff toyTemplate

theorem sector_scaled_template_control (u : Fin (2 ^ 2)) :
    packedColorPlane (0 : Fin 3) (1 : Fin 3) (integerPacked toyCoeff)
      (twoSiteFrame.embedMask u) = 0 :=
  packedColorPlane_sector_zero_of_template twoSiteFrame toyCoeff 3 toyTemplate
    (by decide) toyBind toyZero u

#print axioms sector_scaled_template_control

end

end FCP.BFSSFixed52Independent
