import FullRotations

/-! SUPPLEMENT, not qualified. Mathematics Project Lead, 2026-12-26. It states what "rotation invariant" means without naming a group.

A vector is unchanged by the rotation average exactly when it is unchanged by the rotation in every one of the 36 coordinate planes, by every angle, acting on positions and fermions at once. Nothing has to be known about how large the generated group is. -/
set_option autoImplicit false

namespace FCP.ThirtySixPlanes
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.QuarterTurn FCP.Onto NormedSpace FCP.FermionAlgebra FCP.FullRotations
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator

/-- `g` rotates the plane `(i, j)` by the angle `t`, in space, on spinors and on the fermion space. -/
def IsPlaneRotation (i j : SpaceIndex) (t : ℝ) (g : RotationAmbient) : Prop :=
  (g.1 : Matrix SpaceIndex SpaceIndex ℝ) = exp (t • QuarterTurn.G i j) ∧ (g.2.1 : GammaMatrix) = exp (t • pairedAlgebraData.sourceSpinPlaneGenerator i j) ∧ (g.2.2 : Op) = exp ((t : ℂ) • K i j)

/-- For every plane and angle there is exactly one such element, and it lies in the generated group. -/
theorem existsUnique_plane {i j : SpaceIndex} (hij : i ≠ j) (t : ℝ) : ∃! g, IsPlaneRotation i j t g := by
  obtain ⟨g, -, h⟩ := all_planes i j hij t
  exact ⟨g, h, fun g' h' => Prod.ext (Subtype.ext (h'.1.trans h.1.symm)) (Prod.ext (Subtype.ext (h'.2.1.trans h.2.1.symm)) (Subtype.ext (h'.2.2.trans h.2.2.symm)))⟩

theorem plane_mem {i j : SpaceIndex} (hij : i ≠ j) {t : ℝ} {g : RotationAmbient} (h : IsPlaneRotation i j t g) : g ∈ Subgroup.closure (Set.range pairedRotationGenerator) := by
  obtain ⟨g', hg', h'⟩ := all_planes i j hij t
  rwa [(existsUnique_plane hij t).unique h h']

/-- The stabiliser of a vector. -/
def stab (v : FullL2 2) : Subgroup RotationAmbient where
  carrier := {g | pairedRotationL2 g v = v}
  one_mem' := by change pairedRotationL2 1 v = v; rw [pairedRotationL2_one]
  mul_mem' := fun {a b} ha hb => by
    change pairedRotationL2 (a * b) v = v
    rw [pairedRotationL2_mul]
    rw [show pairedRotationL2 b v = v from hb]; exact ha
  inv_mem' := fun {a} ha => by
    change pairedRotationL2 a⁻¹ v = v
    calc pairedRotationL2 a⁻¹ v = pairedRotationL2 a⁻¹ (pairedRotationL2 a v) := by rw [show pairedRotationL2 a v = v from ha]
      _ = pairedRotationL2 (a⁻¹ * a) v := by rw [pairedRotationL2_mul]
      _ = v := by rw [inv_mul_cancel, pairedRotationL2_one]

/-- **Rotation invariant = unchanged by the rotations in all 36 coordinate planes, by all angles.** -/
theorem invariant_iff_planes (v : FullL2 2) : pairedRotationHaarProjection v = v ↔ ∀ i j : SpaceIndex, i ≠ j → ∀ (t : ℝ) (g : RotationAmbient), IsPlaneRotation i j t g → pairedRotationL2 g v = v := by
  rw [fixed_iff]
  constructor
  · exact fun h i j hij t g hg => h g (plane_mem hij hg)
  · intro h g hg
    refine (Subgroup.closure_le (stab v)).mpr ?_ hg
    rintro _ ⟨⟨⟨i, hi⟩, t⟩, rfl⟩
    exact h i 8 hi t _ ⟨gen_space i hi t, gen_spin i hi t, gen_fermion i hi t⟩

#print axioms existsUnique_plane
#print axioms invariant_iff_planes
end
end FCP.ThirtySixPlanes
