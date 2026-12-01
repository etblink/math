import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD30PairedHamiltonianAveraging
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD7RealPlaneRotations
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-! The finite-dimensional compact closure of literal paired rotation triples. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD31
noncomputable section
open OAI.BFSSQuantum Set
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD30
open scoped Matrix.Norms.L2Operator

private theorem compactUnitary (R : Type*) [NormedRing R] [StarRing R]
    [CStarRing R] [ProperSpace R] [ContinuousStar R] [Nontrivial R] :
    CompactSpace (unitary R) := by
  have hsubset : (unitary R : Set R) ⊆ Metric.closedBall (0 : R) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarRing.norm_of_mem_unitary hx).le
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : R) 1).of_isClosed_subset isClosed_unitary hsubset)

private theorem compactOrthogonal (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    CompactSpace (unitary (Matrix ι ι ℝ)) := by
  let : ProperSpace (Matrix ι ι ℝ) := FiniteDimensional.proper ℝ (Matrix ι ι ℝ)
  exact compactUnitary (Matrix ι ι ℝ)

private theorem compactFermionUnitary (n : ℕ) [Nonempty (Fin n)] :
    CompactSpace (unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) := PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  let : ProperSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    FiniteDimensional.proper ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
  exact compactUnitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

private def signedWord {I T G : Type*} [Group G]
    (gen : I × T → G) (w : List (I × T × Bool)) : G :=
  w.foldr (fun s x =>
    (if s.2.2 then (gen (s.1, s.2.1))⁻¹ else gen (s.1, s.2.1)) * x) 1

private theorem range_signedWord {I T G : Type*} [Group G] (gen : I × T → G) :
    Set.range (signedWord gen) = (Subgroup.closure (Set.range gen) : Set G) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact one_mem _
    | cons s w ih =>
      rcases s with ⟨i, t, b⟩
      have h : gen (i, t) ∈ Subgroup.closure (Set.range gen) :=
        Subgroup.subset_closure (Set.mem_range_self (i, t))
      cases b
      · exact mul_mem h ih
      · exact mul_mem (inv_mem h) ih
  · intro g hg
    refine Subgroup.closure_induction_left
      (p := fun x _ => x ∈ Set.range (signedWord gen)) ?_ ?_ ?_ hg
    · exact ⟨[], rfl⟩
    · rintro _ ⟨⟨i, t⟩, rfl⟩ _ _ ⟨w, rfl⟩
      exact ⟨(i, t, false) :: w, rfl⟩
    · rintro _ ⟨⟨i, t⟩, rfl⟩ _ _ ⟨w, rfl⟩
      exact ⟨(i, t, true) :: w, rfl⟩

private theorem realMatrix_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : A.transpose * A = 1 ∧ A * A.transpose = 1) :
    A ∈ unitary (Matrix ι ι ℝ) := by
  apply (Unitary.mem_iff).mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact h

abbrev RotationAmbient :=
  unitary (Matrix SpaceIndex SpaceIndex ℝ) × unitary (Matrix SpinIndex SpinIndex ℝ) ×
    unitary (Fermion 2 →L[ℂ] Fermion 2)

private theorem unitary_topologicalGroup (R : Type*) [NormedRing R] [StarRing R]
    [ContinuousStar R] : IsTopologicalGroup (unitary R) :=
  inferInstance

private theorem fockUnitary_topologicalGroup (n : ℕ) :
    IsTopologicalGroup (unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) := PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  exact unitary_topologicalGroup (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

set_option maxRecDepth 4096 in
theorem pairedRotationAmbient_topologicalGroup : IsTopologicalGroup RotationAmbient := by
  let : IsTopologicalGroup (unitary (Matrix SpaceIndex SpaceIndex ℝ)) :=
    unitary_topologicalGroup (Matrix SpaceIndex SpaceIndex ℝ)
  let : IsTopologicalGroup (unitary (Matrix SpinIndex SpinIndex ℝ)) :=
    unitary_topologicalGroup (Matrix SpinIndex SpinIndex ℝ)
  let : IsTopologicalGroup (unitary (Fermion 2 →L[ℂ] Fermion 2)) :=
    fockUnitary_topologicalGroup (2 ^ (8 * colorDim 2))
  let : IsTopologicalGroup
    (unitary (Matrix SpinIndex SpinIndex ℝ) × unitary (Fermion 2 →L[ℂ] Fermion 2)) :=
    Prod.instIsTopologicalGroup
  exact Prod.instIsTopologicalGroup

attribute [local instance] pairedRotationAmbient_topologicalGroup

abbrev RotationIndex := {i : SpaceIndex // i ≠ 8}

set_option maxRecDepth 4096 in
def pairedRotationGenerator (p : RotationIndex × ℝ) : RotationAmbient :=
  (⟨realSpatialPlaneRotation p.1.val p.2, realMatrix_mem_unitary _
      (realSpatialPlaneRotation_orthogonal p.1.val p.2)⟩,
    ⟨realSpinPlaneRotation pairedAlgebraData p.1.val p.2, realMatrix_mem_unitary _
      (realSpinPlaneRotation_orthogonal pairedAlgebraData p.1.val p.2)⟩,
    planeUnitary pairedAlgebraData p.1.val p.2)

def pairedRotationWord (w : List PairedPlaneStep) : RotationAmbient :=
  signedWord pairedRotationGenerator w

def pairedCompactRotationGroup : Subgroup RotationAmbient :=
  (Subgroup.closure (Set.range pairedRotationGenerator)).topologicalClosure

set_option maxRecDepth 4096 in
theorem pairedCompactRotationGroup_compact :
    CompactSpace (↥pairedCompactRotationGroup) := by
  let : CompactSpace (unitary (Matrix SpaceIndex SpaceIndex ℝ)) := compactOrthogonal SpaceIndex
  let : CompactSpace (unitary (Matrix SpinIndex SpinIndex ℝ)) := compactOrthogonal SpinIndex
  let : CompactSpace (unitary (Fermion 2 →L[ℂ] Fermion 2)) :=
    compactFermionUnitary (2 ^ (8 * colorDim 2))
  have hclosed : IsClosed (pairedCompactRotationGroup : Set RotationAmbient) :=
    Subgroup.isClosed_topologicalClosure (Subgroup.closure (Set.range pairedRotationGenerator))
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

theorem pairedCompactRotationGroup_eq_wordClosure :
    (pairedCompactRotationGroup : Set RotationAmbient) = closure (Set.range pairedRotationWord) := by
  rw [pairedCompactRotationGroup, Subgroup.topologicalClosure_coe]
  exact congrArg closure (range_signedWord pairedRotationGenerator).symm

/-- A continuous evaluation of two orbit coordinates can use the same approximating words. -/
theorem pairedCompactRotation_eval_mem_wordClosure {X : Type*} [TopologicalSpace X]
    (evaluate : RotationAmbient → X) (hcontinuous : Continuous evaluate)
    (g : pairedCompactRotationGroup) :
    evaluate (g : RotationAmbient) ∈ closure (Set.range fun w => evaluate (pairedRotationWord w)) := by
  let S : Set X := closure (Set.range fun w => evaluate (pairedRotationWord w))
  have hclosed : IsClosed (evaluate ⁻¹' S) := isClosed_closure.preimage hcontinuous
  have hsub : Set.range pairedRotationWord ⊆ evaluate ⁻¹' S := by
    rintro _ ⟨w, rfl⟩
    exact subset_closure (Set.mem_range_self w)
  have hg : (g : RotationAmbient) ∈ closure (Set.range pairedRotationWord) := by
    rw [← pairedCompactRotationGroup_eq_wordClosure]
    exact g.property
  exact (closure_minimal hsub hclosed) hg

#print axioms pairedCompactRotationGroup_compact
#print axioms pairedCompactRotationGroup_eq_wordClosure
#print axioms pairedCompactRotation_eval_mem_wordClosure
end
end FCP.BFSSP3AuxHardyG18HBD31
