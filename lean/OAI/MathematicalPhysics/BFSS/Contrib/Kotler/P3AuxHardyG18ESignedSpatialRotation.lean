import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18DMomentIsometryCovariance

/-! G18E: exact signed spatial rotations on the original Boson 2.
Use PiLp coordinate isometries, not an additional spatial carrier.
For the row convention X O and B = E_i8 - E_8i, the quarter turn
has output i = -X_8 and output 8 = X_i. The i=8 case is identity. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18E
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18C
open scoped BigOperators

def signSpatial (s : Finset SpaceIndex) : Boson 2 ≃ₗᵢ[ℝ] Boson 2 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun p : SpaceIndex × ColorIndex 2 =>
      if p.1 ∈ s then LinearIsometryEquiv.neg ℝ
      else LinearIsometryEquiv.refl ℝ ℝ)

theorem signSpatial_apply (s : Finset SpaceIndex) (X : Boson 2)
    (k : SpaceIndex) (A : ColorIndex 2) :
    signSpatial s X (k, A) = if k ∈ s then -X (k, A) else X (k, A) := by
  change (if k ∈ s then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ) (X (k, A)) = _
  split <;> rfl

def swapSpatial (i : SpaceIndex) : Boson 2 ≃ₗᵢ[ℝ] Boson 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((Equiv.swap i (8 : SpaceIndex)).prodCongr (Equiv.refl (ColorIndex 2)))

theorem swapSpatial_apply (i : SpaceIndex) (X : Boson 2)
    (k : SpaceIndex) (A : ColorIndex 2) :
    swapSpatial i X (k, A) = X (Equiv.swap i 8 k, A) := by
  change X ((Equiv.swap i 8).symm k, A) = _
  rw [Equiv.symm_swap]

def halfSpatial (i : SpaceIndex) : Boson 2 ≃ₗᵢ[ℝ] Boson 2 :=
  if i = 8 then LinearIsometryEquiv.refl ℝ (Boson 2)
  else signSpatial {i, 8}

def quarterSpatial (i : SpaceIndex) : Boson 2 ≃ₗᵢ[ℝ] Boson 2 :=
  if i = 8 then LinearIsometryEquiv.refl ℝ (Boson 2)
  else (swapSpatial i).trans (signSpatial {i})

/-- The half-turn flips exactly the two plane axes, leaving the
degenerate identity case and all transverse coordinates intact. -/
theorem halfSpatial_apply (i k : SpaceIndex) (X : Boson 2) (A : ColorIndex 2) :
    halfSpatial i X (k, A) =
      if i = 8 then X (k, A)
      else if k = i ∨ k = 8 then -X (k, A) else X (k, A) := by
  by_cases hi : i = 8
  · simp [halfSpatial, hi]
  · rw [halfSpatial, ite_eq_right hi, ite_eq_right hi, signSpatial_apply]
    simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Exact positive quarter-turn coordinates in the row-storage convention. -/
theorem quarterSpatial_apply (i k : SpaceIndex) (X : Boson 2) (A : ColorIndex 2) :
    quarterSpatial i X (k, A) =
      if i = 8 then X (k, A)
      else if k = i then -X (8, A) else if k = 8 then X (i, A) else X (k, A) := by
  by_cases hi : i = 8
  · simp [quarterSpatial, hi]
  · rw [quarterSpatial, ite_eq_right hi, ite_eq_right hi]
    change signSpatial {i} (swapSpatial i X) (k, A) = _
    rw [signSpatial_apply]
    simp only [Finset.mem_singleton, swapSpatial_apply]
    by_cases hki : k = i
    · subst k
      simp
    · by_cases hk8 : k = 8
      · subst k
        simp [hki]
      · simp [hki, hk8, Equiv.swap_apply_of_ne_of_ne hki hk8]

/-- A half-turn preserves every squared spatial axis moment. -/
theorem halfSpatial_axisSquare (i k : SpaceIndex) (X : Boson 2) :
    axisSquare k (halfSpatial i X) = axisSquare k X := by
  unfold axisSquare
  apply Finset.sum_congr rfl
  intro A _
  rw [halfSpatial_apply]
  split
  · rfl
  · split <;> ring

/-- The quarter-turn exchanges the ninth-axis square into axis i. -/
theorem quarterSpatial_axisSquare (i : SpaceIndex) (X : Boson 2) :
    axisSquare i (quarterSpatial i X) = axisSquare 8 X := by
  unfold axisSquare
  apply Finset.sum_congr rfl
  intro A _
  rw [quarterSpatial_apply]
  by_cases hi : i = 8
  · subst i
    simp
  · simp [hi]

#print axioms halfSpatial_apply
#print axioms quarterSpatial_apply
#print axioms halfSpatial_axisSquare
#print axioms quarterSpatial_axisSquare
end
end FCP.BFSSP3AuxHardyG18E
