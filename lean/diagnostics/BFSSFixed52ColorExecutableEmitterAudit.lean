import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorExecutableEmitter

/-! Independent emitter controls at widths zero, two and eight.
The maximal pilot literal list is derived from the frozen seed; it is not a
global seed binding, and no source lookup equality is claimed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

def emitterEmptyLayout : Plane01Layout 0 where
  representative := 3
  site := Fin.elim0
  index := fun _ => none
  index_site := by decide +kernel
  site_index := by decide +kernel
  inactive_equal := by decide +kernel
  active_ne := by decide +kernel
  ordered := by intro i; exact Fin.elim0 i

def emitterTwoLayout : Plane01Layout 2 where
  representative := 9
  site := fun i => ⟨i.val, by have hi := i.isLt; omega⟩
  index := fun j => if h : j.val < 2 then some ⟨j.val, h⟩ else none
  index_site := by decide +kernel
  site_index := by decide +kernel
  inactive_equal := by decide +kernel
  active_ne := by decide +kernel
  ordered := by intro i j h; exact h

def emitterMaxLayout : Plane01Layout 8 where
  representative := 2396745
  site := id
  index := some
  index_site := fun _ => rfl
  site_index := by decide +kernel
  inactive_equal := by decide +kernel
  active_ne := by decide +kernel
  ordered := fun _ _ h => h

private def emitterToyTemplate (u : Fin (2 ^ 2)) : ℤ :=
  if u.val = 0 ∨ u.val = 3 then 1 else 0

private theorem emitterToyZero (u : Fin (2 ^ 2)) :
    templateResidual (k := 2) emitterToyTemplate u = 0 := by
  fin_cases u <;> decide +kernel

theorem emitter_empty_control :
    emitPlane01Records emitterEmptyLayout 5 (fun _ => 1) = [(3, 5)] := by
  decide +kernel

#print axioms emitter_empty_control

theorem emitter_two_control :
    emitPlane01Records emitterTwoLayout 3 emitterToyTemplate = [(9, 3), (18, 3)] := by
  decide +kernel

#print axioms emitter_two_control

private def emitterMaxTemplate (u : Fin (2 ^ 8)) : ℤ :=
  ([
    10, 0, 0, -5, 0, -5, -5, 0, 0, -5, -5, 0, -5, 0, 0, -12,
    0, 13, 4, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, -3, 0,
    0, 4, 13, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, -3, 0, 0,
    -5, 0, 0, 6, 0, 3, 3, 0, 0, 3, 3, 0, 0, 0, 0, -5,
    0, 4, 4, 0, 13, 0, 0, 0, 4, 0, 0, -3, 0, 0, 0, 0,
    -5, 0, 0, 3, 0, 6, 3, 0, 0, 3, 0, 0, 3, 0, 0, -5,
    -5, 0, 0, 3, 0, 3, 6, 0, 0, 0, 3, 0, 3, 0, 0, -5,
    0, 0, 0, 0, 0, 0, 0, 13, -3, 0, 0, 4, 0, 4, 4, 0,
    0, 4, 4, 0, 4, 0, 0, -3, 13, 0, 0, 0, 0, 0, 0, 0,
    -5, 0, 0, 3, 0, 3, 0, 0, 0, 6, 3, 0, 3, 0, 0, -5,
    -5, 0, 0, 3, 0, 0, 3, 0, 0, 3, 6, 0, 3, 0, 0, -5,
    0, 0, 0, 0, -3, 0, 0, 4, 0, 0, 0, 13, 0, 4, 4, 0,
    -5, 0, 0, 0, 0, 3, 3, 0, 0, 3, 3, 0, 6, 0, 0, -5,
    0, 0, -3, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 13, 4, 0,
    0, -3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 4, 13, 0,
    -12, 0, 0, -5, 0, -5, -5, 0, 0, -5, -5, 0, -5, 0, 0, 10] : List ℤ)[u.val]?.getD 0

private def emitterMaxExpected : List (ℕ × ℤ) :=
  [
    (2396745, 20), (2396754, -10), (2396810, -10), (2396817, -10), (2397258, -10),
    (2397265, -10), (2397321, -10), (2397330, -24), (2400842, 26), (2400849, 8),
    (2400905, 8), (2401353, 8), (2401425, -6), (2429514, 8), (2429521, 26),
    (2429577, 8), (2430025, 8), (2430090, -6), (2433609, -10), (2433618, 12),
    (2433674, 6), (2433681, 6), (2434122, 6), (2434129, 6), (2434194, -10),
    (2658890, 8), (2658897, 8), (2658953, 26), (2659401, 8), (2659410, -6),
    (2662985, -10), (2662994, 6), (2663050, 12), (2663057, 6), (2663498, 6),
    (2663561, 6), (2663570, -10), (2691657, -10), (2691666, 6), (2691722, 6),
    (2691729, 12), (2692177, 6), (2692233, 6), (2692242, -10), (2695826, 26),
    (2696265, -6), (2696274, 8), (2696330, 8), (2696337, 8), (4493898, 8),
    (4493905, 8), (4493961, 8), (4493970, -6), (4494409, 26), (4497993, -10),
    (4498002, 6), (4498058, 6), (4498506, 12), (4498513, 6), (4498569, 6),
    (4498578, -10), (4526665, -10), (4526674, 6), (4526737, 6), (4527178, 6),
    (4527185, 12), (4527241, 6), (4527250, -10), (4530825, -6), (4530834, 8),
    (4531282, 26), (4531338, 8), (4531345, 8), (4756041, -10), (4756106, 6),
    (4756113, 6), (4756554, 6), (4756561, 6), (4756617, 12), (4756626, -10),
    (4760145, -6), (4760210, 8), (4760658, 8), (4760714, 26), (4760721, 8),
    (4788810, -6), (4788882, 8), (4789330, 8), (4789386, 8), (4789393, 26),
    (4792905, -24), (4792914, -10), (4792970, -10), (4792977, -10), (4793418, -10),
    (4793425, -10), (4793481, -10), (4793490, 20)]

theorem emitter_maximal_exact_records :
    emitPlane01Records emitterMaxLayout 2 emitterMaxTemplate = emitterMaxExpected := by
  decide +kernel

#print axioms emitter_maximal_exact_records

theorem emitter_maximal_count : emitterMaxExpected.length = 98 := by
  decide +kernel

#print axioms emitter_maximal_count

section
attribute [local irreducible] emitterTwoLayout emitterToyTemplate emitPlane01Records

theorem emitter_two_global_zero (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val [(9, 3), (18, 3)]) 0 1 m = 0 := by
  have h := emitPlane01Records_residual_zero emitterTwoLayout 3 emitterToyTemplate
    emitterToyZero m
  rw [emitter_two_control] at h
  exact h

#print axioms emitter_two_global_zero

end
end FCP.BFSSFixed52Independent
