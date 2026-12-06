import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD63MovingOrbitalDerivative

/-! Transport the original row-convention orbital velocity by the positive quarter turn. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD66B
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18E FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD45 FCP.BFSSP3AuxHardyG18HBD63
open scoped BigOperators

/-- The row action of `Eᵢⱼ - Eⱼᵢ` on the original bosonic coordinates. -/
def nonStarOrbitalVelocity (i j : SpaceIndex) (X : Boson 2) : Boson 2 :=
  WithLp.toLp 2 (fun p : SpaceIndex × ColorIndex 2 =>
    if p.1 = i then -X (j, p.2) else if p.1 = j then X (i, p.2) else 0)

private theorem nonStarOrbitalVelocity_apply (i j k : SpaceIndex) (X : Boson 2)
    (C : ColorIndex 2) :
    nonStarOrbitalVelocity i j X (k, C) =
      if k = i then -X (j, C) else if k = j then X (i, C) else 0 := rfl

private theorem single_column_sum (r c k : SpaceIndex) (X : Boson 2) (C : ColorIndex 2) :
    (∑ l : SpaceIndex, Matrix.single r c (1 : ℝ) l k * X (l, C)) =
      if k = c then X (r, C) else 0 := by
  by_cases h : k = c
  · subst k
    simp [Matrix.single_apply, ite_mul, Finset.sum_ite_eq]
  · simp [h, Ne.symm h]

private theorem orbitalVelocity_row_coordinates (i k : SpaceIndex) (X : Boson 2)
    (C : ColorIndex 2) :
    orbitalVelocity i X (k, C) =
      (if k = 8 then X (i, C) else 0) - (if k = i then X (8, C) else 0) := by
  simp only [orbitalVelocity_apply, realSpatialPlaneGenerator, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib, single_column_sum]

theorem quarterTurn_orbitalVelocity (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8)
    (hij : i ≠ j) (X : Boson 2) :
    (orbitalPlaneIsometry j (Real.pi / 2)).symm
        (orbitalVelocity i (orbitalPlaneIsometry j (Real.pi / 2) X)) =
      nonStarOrbitalVelocity i j X := by
  let q := orbitalPlaneIsometry j (Real.pi / 2)
  have h : orbitalVelocity i (q X) = q (nonStarOrbitalVelocity i j X) := by
    change orbitalVelocity i (orbitalPlaneIsometry j (Real.pi / 2) X) =
      orbitalPlaneIsometry j (Real.pi / 2) (nonStarOrbitalVelocity i j X)
    rw [orbitalPlaneIsometry_pi_div_two j X,
      orbitalPlaneIsometry_pi_div_two j (nonStarOrbitalVelocity i j X)]
    apply PiLp.ext
    rintro ⟨k, C⟩
    change orbitalVelocity i (quarterSpatial j X) (k, C) =
      quarterSpatial j (nonStarOrbitalVelocity i j X) (k, C)
    simp only [orbitalVelocity_row_coordinates, quarterSpatial_apply, nonStarOrbitalVelocity_apply]
    have hji : j ≠ i := Ne.symm hij
    have h8i : (8 : SpaceIndex) ≠ i := Ne.symm hi
    have h8j : (8 : SpaceIndex) ≠ j := Ne.symm hj
    by_cases hki : k = i
    · subst k
      simp_all
    · by_cases hkj : k = j
      · subst k
        simp_all
      · by_cases hk8 : k = 8
        · subst k
          simp_all
        · simp_all
  change q.symm (orbitalVelocity i (q X)) = _
  rw [h, q.symm_apply_apply]

#print axioms quarterTurn_orbitalVelocity

theorem conjugatedOrbitalCurve_hasDerivAt_zero (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8)
    (hij : i ≠ j) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => (orbitalPlaneIsometry j (Real.pi / 2)).symm
      (orbitalPlaneIsometry i t (orbitalPlaneIsometry j (Real.pi / 2) X)))
      (nonStarOrbitalVelocity i j X) 0 := by
  let q := orbitalPlaneIsometry j (Real.pi / 2)
  let L := q.symm.toLinearIsometry.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (orbitalCurve_hasDerivAt_zero i (q X))
  change HasDerivAt (fun t : ℝ => q.symm (orbitalPlaneIsometry i t (q X)))
    (q.symm (orbitalVelocity i (q X))) 0 at h
  rw [show q.symm (orbitalVelocity i (q X)) = nonStarOrbitalVelocity i j X from
    quarterTurn_orbitalVelocity i j hi hj hij X] at h
  exact h

#print axioms conjugatedOrbitalCurve_hasDerivAt_zero

theorem movingNonStarSmoothColumn_hasDerivAt_zero (f : SmoothCore 2) (i j : SpaceIndex)
    (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => f ((orbitalPlaneIsometry j (Real.pi / 2)).symm
      (orbitalPlaneIsometry i t (orbitalPlaneIsometry j (Real.pi / 2) X))))
      (fderiv ℝ (f : Boson 2 → Fermion 2) X (nonStarOrbitalVelocity i j X)) 0 := by
  let q := orbitalPlaneIsometry j (Real.pi / 2)
  have hzero : q.symm (orbitalPlaneIsometry i 0 (q X)) = X := by
    rw [orbitalCurve_zero, q.symm_apply_apply]
  have hf : HasFDerivAt (f : Boson 2 → Fermion 2)
      (fderiv ℝ (f : Boson 2 → Fermion 2) X) X :=
    (f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact hf.comp_hasDerivAt_of_eq 0 (conjugatedOrbitalCurve_hasDerivAt_zero i j hi hj hij X)
    hzero.symm

#print axioms movingNonStarSmoothColumn_hasDerivAt_zero
end
end FCP.BFSSP3AuxHardyG18HBD66B
