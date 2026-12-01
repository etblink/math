import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1BOriginalIndividualHardy

/-! Spinor covariance of the original charge columns of rotation-fixed states. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD34
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD20
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD22 FCP.BFSSP3AuxHardyG18HBD28
open FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] pairedRotationAmbient_topologicalGroup

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

/-- Read the original real spinor matrix from a paired rotation triple. -/
def pairedRotationSpinMatrix (g : RotationAmbient) : Matrix SpinIndex SpinIndex ℝ :=
  g.2.1

private theorem pairedRotationSpinMatrix_one : pairedRotationSpinMatrix 1 = 1 := rfl

private theorem pairedRotationSpinMatrix_mul (g h : RotationAmbient) :
    pairedRotationSpinMatrix (g * h) = pairedRotationSpinMatrix g * pairedRotationSpinMatrix h := rfl

private theorem pairedRotationSpinMatrix_inv_entry (g : RotationAmbient) (a b : SpinIndex) :
    pairedRotationSpinMatrix g⁻¹ b a = pairedRotationSpinMatrix g a b := by
  change (star (pairedRotationSpinMatrix g)) b a = pairedRotationSpinMatrix g a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_apply]

private def spinColumnMix (y : SpinIndex → FullL2 2) (g : RotationAmbient)
    (a : SpinIndex) : FullL2 2 :=
  ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix g b a) : ℂ) • y b

private def IntertwinesAt (y : SpinIndex → FullL2 2) (g : RotationAmbient) : Prop :=
  ∀ a, pairedRotationL2 g (y a) = spinColumnMix y g a

private theorem intertwines_one (y : SpinIndex → FullL2 2) : IntertwinesAt y 1 := by
  intro a
  rw [pairedRotationL2_one]
  symm
  calc
    spinColumnMix y 1 a = (↑(pairedRotationSpinMatrix 1 a a) : ℂ) • y a := by
      unfold spinColumnMix
      apply Finset.sum_eq_single a
      · intro b _ hba
        simp [pairedRotationSpinMatrix_one, Matrix.one_apply, hba]
      · simp
    _ = y a := by simp [pairedRotationSpinMatrix_one, Matrix.one_apply]

private theorem intertwines_mul (y : SpinIndex → FullL2 2) (g h : RotationAmbient)
    (hg : IntertwinesAt y g) (hh : IntertwinesAt y h) :
    IntertwinesAt y (g * h) := by
  intro a
  have hcolumn (b : SpinIndex) : pairedRotationL2 g (y b) = spinColumnMix y g b := hg b
  calc
    pairedRotationL2 (g * h) (y a) = pairedRotationL2 g (spinColumnMix y h a) := by
      rw [pairedRotationL2_mul, hh a]
    _ = ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix h b a) : ℂ) • spinColumnMix y g b := by
      simp only [spinColumnMix, map_sum, map_smul, hcolumn]
    _ = ∑ b : SpinIndex, ∑ c : SpinIndex,
        ((↑(pairedRotationSpinMatrix h b a) : ℂ) * (↑(pairedRotationSpinMatrix g c b) : ℂ)) •
          y c := by
      simp only [spinColumnMix, Finset.smul_sum, smul_smul]
    _ = ∑ c : SpinIndex, ∑ b : SpinIndex,
        ((↑(pairedRotationSpinMatrix h b a) : ℂ) * (↑(pairedRotationSpinMatrix g c b) : ℂ)) •
          y c := Finset.sum_comm
    _ = spinColumnMix y (g * h) a := by
      simp only [spinColumnMix, pairedRotationSpinMatrix_mul, Matrix.mul_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, mul_comm]

private theorem spinColumnMix_continuous (y : SpinIndex → FullL2 2) (a : SpinIndex) :
    Continuous (fun g => spinColumnMix y g a) := by
  unfold spinColumnMix
  have hspin : Continuous pairedRotationSpinMatrix :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  refine continuous_finsetSum Finset.univ fun b _ => ?_
  have hentry : Continuous (fun g : RotationAmbient => pairedRotationSpinMatrix g b a) :=
    (continuous_apply a).comp ((continuous_apply b).comp hspin)
  exact (Complex.continuous_ofReal.comp hentry).smul continuous_const

private theorem rotationGenerator_mem (i : RotationIndex) (t : ℝ) :
    pairedRotationGenerator (i, t) ∈ pairedCompactRotationGroup :=
  (Subgroup.le_topologicalClosure (Subgroup.closure (Set.range pairedRotationGenerator)))
    (Subgroup.subset_closure (Set.mem_range_self (i, t)))

private theorem rotationL2_inv_generator (i : RotationIndex) (t : ℝ) (v : FullL2 2) :
    pairedRotationL2 (pairedRotationGenerator (i, t))⁻¹ v =
      (pairedPlaneL2Action i.val t).symm v := by
  have h := pairedRotationL2_word [(i, t, true)] v
  change pairedRotationL2 ((pairedRotationGenerator (i, t))⁻¹ * 1) v =
    (pairedPlaneL2Action i.val t).symm v at h
  simpa only [mul_one] using h

private theorem plane_intertwines (u : (T₀).domain)
    (hfix : ∀ g : PairedRotationGroup,
      pairedRotationAction g ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (i : RotationIndex) (t : ℝ) :
    IntertwinesAt (originalMinimalHilbertOutputEquiv (T₀ u)) (pairedRotationGenerator (i, t)) ∧
      IntertwinesAt (originalMinimalHilbertOutputEquiv (T₀ u)) (pairedRotationGenerator (i, t))⁻¹ := by
  let U := pairedPlaneL2Action i.val t
  let x : FullL2 2 := ((u : P₀) : FullL2 2)
  let y := originalMinimalHilbertOutputEquiv (T₀ u)
  have hU : U x = x :=
    (pairedRotationL2_generator i t x).symm.trans
      (hfix ⟨pairedRotationGenerator (i, t), rotationGenerator_mem i t⟩)
  have hUinv : U.symm x = x := by
    apply U.injective
    rw [U.apply_symm_apply, hU]
  constructor
  · intro a
    obtain ⟨v, hv⟩ := pairedPlanePullback_nativeChargeColumn i.val i.property t u
    have hstate : ((v : P₀) : FullL2 2) = U.symm x := congrArg Prod.fst hv
    have hsame : v = u :=
      Subtype.ext (Subtype.ext (hstate.trans hUinv))
    have hcol : y a = ∑ b : SpinIndex,
        (↑(realSpinPlaneRotation pairedAlgebraData i.val t b a) : ℂ) • U.symm (y b) := by
      rw [hsame] at hv
      exact congrFun (congrArg Prod.snd hv) a
    rw [pairedRotationL2_generator]
    change U (y a) = ∑ b : SpinIndex,
      (↑(realSpinPlaneRotation pairedAlgebraData i.val t b a) : ℂ) • y b
    have h := congrArg (fun z : FullL2 2 => U z) hcol
    simpa only [map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply] using h
  · intro a
    obtain ⟨v, hv⟩ := pairedPlanePushforward_nativeChargeColumn i.val i.property t u
    have hstate : ((v : P₀) : FullL2 2) = U x := congrArg Prod.fst hv
    have hsame : v = u :=
      Subtype.ext (Subtype.ext (hstate.trans hU))
    have hcol : y a = ∑ b : SpinIndex,
        (↑(realSpinPlaneRotation pairedAlgebraData i.val t a b) : ℂ) • U (y b) := by
      rw [hsame] at hv
      exact congrFun (congrArg Prod.snd hv) a
    rw [rotationL2_inv_generator]
    simp only [spinColumnMix, pairedRotationSpinMatrix_inv_entry]
    change U.symm (y a) = ∑ b : SpinIndex,
      (↑(realSpinPlaneRotation pairedAlgebraData i.val t a b) : ℂ) • y b
    have h := congrArg (fun z : FullL2 2 => U.symm z) hcol
    simpa only [map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply] using h

private theorem word_intertwines (u : (T₀).domain)
    (hfix : ∀ g : PairedRotationGroup,
      pairedRotationAction g ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (w : List PairedPlaneStep) :
    IntertwinesAt (originalMinimalHilbertOutputEquiv (T₀ u)) (pairedRotationWord w) := by
  let y := originalMinimalHilbertOutputEquiv (T₀ u)
  induction w with
  | nil => exact intertwines_one y
  | cons s w ih =>
    obtain ⟨i, t, inverse⟩ := s
    have hp := plane_intertwines u hfix i t
    cases inverse
    · exact intertwines_mul y (pairedRotationGenerator (i, t)) (pairedRotationWord w) hp.1 ih
    · exact intertwines_mul y (pairedRotationGenerator (i, t))⁻¹ (pairedRotationWord w) hp.2 ih

/-- The exact native charge column of a Haar-fixed state intertwines the compact action. -/
theorem pairedFixedNativeSpinColumn (u : (T₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (g : PairedRotationGroup) (a : SpinIndex) :
    pairedRotationAction g (originalMinimalHilbertOutputEquiv (T₀ u) a) =
      ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) •
        originalMinimalHilbertOutputEquiv (T₀ u) b := by
  have hfix : ∀ h : PairedRotationGroup,
      pairedRotationAction h (pairedRotationHaarProjection ((u : P₀) : FullL2 2)) =
        pairedRotationHaarProjection ((u : P₀) : FullL2 2) :=
    pairedRotationHaarProjection_mem_fixed ((u : P₀) : FullL2 2)
  rw [hu] at hfix
  let y := originalMinimalHilbertOutputEquiv (T₀ u)
  let S : Set RotationAmbient := {h | pairedRotationL2 h (y a) = spinColumnMix y h a}
  have hS : IsClosed S :=
    isClosed_eq (pairedRotationL2_strongContinuous (y a)) (spinColumnMix_continuous y a)
  have hsub : Set.range pairedRotationWord ⊆ S := by
    rintro _ ⟨w, rfl⟩
    exact word_intertwines u hfix w a
  have hg : (g : RotationAmbient) ∈ closure (Set.range pairedRotationWord) := by
    rw [← pairedCompactRotationGroup_eq_wordClosure]
    exact g.property
  exact (closure_minimal hsub hS) hg

/-- Identify the transforming columns with the literal individual closed-charge outputs. -/
theorem pairedFixedHamiltonianChargeIntertwines (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (g : PairedRotationGroup) (a : SpinIndex) :
    pairedRotationAction g (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) =
      ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) •
        (Q₀ b (pairedIndividualInput b (X₀ u)) : FullL2 2) := by
  have h := pairedFixedNativeSpinColumn (X₀ u) hu g a
  simpa only [paired_native_output] using h

#print axioms pairedFixedNativeSpinColumn
#print axioms pairedFixedHamiltonianChargeIntertwines
end
end FCP.BFSSP3AuxHardyG18HBD34
