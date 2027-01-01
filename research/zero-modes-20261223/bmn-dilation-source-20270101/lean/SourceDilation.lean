import CoreDilation
import BMNDilationTransport
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G3OriginalChargeNormalOrderProbe

/-! Literal source kinetic and quadratic terms. The definitions split
AlgebraData.charge by its two actual summands. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNDilation
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2PhysicalDomainL6G3
open scoped BigOperators
variable {N : ℕ}

def basisK (M : AlgebraData N) (α : SpinIndex) : SourceEnd N :=
  ∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ β : SpinIndex,
    (-Complex.I * (M.gamma i α β : ℂ)) •
      ((M.fermionAction β A).comp (coordinateDerivative i A))

def basisV (M : AlgebraData N) (α : SpinIndex) : SourceEnd N :=
  ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ A : ColorIndex N,
    ∑ B : ColorIndex N, ∑ C : ColorIndex N, ∑ β : SpinIndex,
    (((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo i j α β : ℝ) : ℂ) •
      ((M.fermionAction β A).comp ((position i B).comp (position j C)))

theorem basis_split (M : AlgebraData N) (α : SpinIndex) :
    M.charge α = basisK M α + basisV M α := rfl

def weightedK (M : AlgebraData N) (w : SpinIndex → ℝ) : SourceEnd N :=
  ∑ α, (w α : ℂ) • basisK M α

def weightedV (M : AlgebraData N) (w : SpinIndex → ℝ) : SourceEnd N :=
  ∑ α, (w α : ℂ) • basisV M α

theorem weighted_split (M : AlgebraData N) (w : SpinIndex → ℝ) :
    sourceAllSpinorCharge M w = weightedK M w + weightedV M w := by
  simp only [sourceAllSpinorCharge, basis_split, smul_add, Finset.sum_add_distrib, weightedK, weightedV]

theorem basisK_transport (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (α : SpinIndex) (f : SmoothCore N) :
    basisK M α (dilate s hs f) = (s : ℂ) • dilate s hs (basisK M α f) := by
  simp only [basisK, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    dilate_derivative, map_smul, dilate_fermion, map_sum, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm (-Complex.I * (M.gamma i α β : ℂ)) (s : ℂ)]

theorem position_pair_transport (s : ℝ) (hs : 0 < s)
    (i j : SpaceIndex) (B C : ColorIndex N) (f : SmoothCore N) :
    position i B (position j C (dilate s hs f)) =
      ((1 / s^2 : ℝ) : ℂ) • dilate s hs (position i B (position j C f)) := by
  rw [dilate_position, map_smul, dilate_position, smul_smul, ← Complex.ofReal_mul]
  congr 1
  have h : s⁻¹ * s⁻¹ = (1 / s^2 : ℝ) := by
    field_simp [hs.ne']
  exact congrArg (fun r : ℝ => (r : ℂ)) h

theorem basisV_transport (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (α : SpinIndex) (f : SmoothCore N) :
    basisV M α (dilate s hs f) = ((1 / s^2 : ℝ) : ℂ) • dilate s hs (basisV M α f) := by
  simp only [basisV, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    position_pair_transport, map_smul, dilate_fermion, map_sum, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm (((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo i j α β : ℝ) : ℂ)
    ((1 / s^2 : ℝ) : ℂ)]

theorem weightedK_transport (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (w : SpinIndex → ℝ) (f : SmoothCore N) :
    weightedK M w (dilate s hs f) = (s : ℂ) • dilate s hs (weightedK M w f) := by
  simp only [weightedK, LinearMap.sum_apply, LinearMap.smul_apply, basisK_transport,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro α _
  rw [mul_comm (w α : ℂ) (s : ℂ)]

theorem weightedV_transport (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (w : SpinIndex → ℝ) (f : SmoothCore N) :
    weightedV M w (dilate s hs f) = ((1 / s^2 : ℝ) : ℂ) • dilate s hs (weightedV M w f) := by
  simp only [weightedV, LinearMap.sum_apply, LinearMap.smul_apply, basisV_transport,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro α _
  rw [mul_comm (w α : ℂ) ((1 / s^2 : ℝ) : ℂ)]

/-- A linear mass field with arbitrary constant coefficients. The BMN
mass is an instance, once its coefficients are identified. -/
def linearField (M : AlgebraData N) (c : SpaceIndex → SpinIndex → ℂ) : SourceEnd N :=
  ∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ β : SpinIndex,
    c i β • ((M.fermionAction β A).comp (position i A))

theorem linearField_transport (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (c : SpaceIndex → SpinIndex → ℂ) (f : SmoothCore N) :
    linearField M c (dilate s hs f) = ((1 / s : ℝ) : ℂ) • dilate s hs (linearField M c f) := by
  simp only [linearField, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    dilate_position, map_smul, dilate_fermion, map_sum, Finset.smul_sum, smul_smul, one_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm (c i β) ((s⁻¹ : ℝ) : ℂ)]

theorem massive_source_transport (M : AlgebraData N) (s m : ℝ) (hs : 0 < s)
    (w : SpinIndex → ℝ) (c : SpaceIndex → SpinIndex → ℂ) (f : SmoothCore N) :
    weightedK M w (dilate s hs f) +
      ((s^3 : ℝ) : ℂ) • weightedV M w (dilate s hs f) +
      (m : ℂ) • linearField M c (dilate s hs f) =
    (s : ℂ) • dilate s hs (sourceAllSpinorCharge M w f +
      ((m/s^2 : ℝ) : ℂ) • linearField M c f) := by
  rw [weighted_split, LinearMap.add_apply]
  exact FCP.BMNOdd.massive_dilation (dilate s hs) (weightedK M w) (weightedV M w)
    (linearField M c) s m hs.ne' (weightedK_transport M s hs w)
    (weightedV_transport M s hs w) (linearField_transport M s hs c) f

theorem massless_source_energy (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (w : SpinIndex → ℝ) (f : SmoothCore N) :
    ‖coreToL2 (weightedK M w (dilate s hs f) +
      ((s^3 : ℝ) : ℂ) • weightedV M w (dilate s hs f))‖ ^ 2 =
    s^2 * ‖coreToL2 (sourceAllSpinorCharge M w f)‖ ^ 2 := by
  rw [weighted_split, LinearMap.add_apply]
  exact FCP.BMNOdd.massless_dilation_energy (dilate s hs) (weightedK M w)
    (weightedV M w) coreToL2 s hs.ne' (weightedK_transport M s hs w)
    (weightedV_transport M s hs w) (dilate_norm s hs) f

end
end FCP.BMNDilation
#print axioms FCP.BMNDilation.basis_split
#print axioms FCP.BMNDilation.weighted_split
#print axioms FCP.BMNDilation.basisK_transport
#print axioms FCP.BMNDilation.position_pair_transport
#print axioms FCP.BMNDilation.basisV_transport
#print axioms FCP.BMNDilation.weightedK_transport
#print axioms FCP.BMNDilation.weightedV_transport
#print axioms FCP.BMNDilation.linearField_transport
#print axioms FCP.BMNDilation.massive_source_transport
#print axioms FCP.BMNDilation.massless_source_energy
