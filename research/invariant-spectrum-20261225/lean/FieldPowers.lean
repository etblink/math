import CoreHamiltonian
import FrozenSource
import diagnostics.Fixed52ExchangeChunks.SeedKBinding
import diagnostics.Fixed52ExchangeChunks.ActualCoreBinding
import diagnostics.BFSSFixed52HaarBridge
import diagnostics.BFSSFixed52ExponentialAudit

/-! LOCAL CANDIDATE, not qualified. Obligation S4: the original fermion field `Y x` is the qualified operator `coreY`, so polynomials of `Y x` on the invariant fermion vector `s` are covariant under gauge transformations and rotations.

New here: `field_eq`. The covariance of the powers is taken from the Fixed52 results (runs 49991489386, 48683264259, 49907672429, 48645709860). -/
set_option autoImplicit false

namespace FCP.FieldPowers
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52 Polynomial

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

/-- The original massless fermion field. -/
abbrev Y (x : Boson 2) : Fermion 2 →L[ℝ] Fermion 2 := (M).deformedFermionField 1 0 x

theorem eps_flip (a b c : Fin 3) : -FCP.BFSSSU2.epsilon3 c b a = FCP.BFSSSU2.epsilon3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [FCP.BFSSSU2.epsilon3]

theorem reorder {ι κ μ V : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [AddCommMonoid V] (f : ι → κ → ι → κ → μ → κ → V) :
    ∑ a, ∑ b, ∑ a', ∑ c, ∑ j, ∑ C, f a b a' c j C = ∑ C, ∑ j, ∑ b, ∑ c, ∑ a, ∑ a', f a b a' c j C := by
  have h1 : ∑ a, ∑ b, ∑ a', ∑ c, ∑ j, ∑ C, f a b a' c j C = ∑ p : ι × κ × ι × κ × μ × κ, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ C, ∑ j, ∑ b, ∑ c, ∑ a, ∑ a', f a b a' c j C = ∑ p : κ × μ × κ × κ × ι × ι, f p.2.2.2.2.1 p.2.2.1 p.2.2.2.2.2 p.2.2.2.1 p.2.1 p.1 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.2, p.2.2.2.2.1, p.2.1, p.2.2.2.1, p.1, p.2.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2, p.2.2.2.1, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem K_apply (a : Fin 3) (i : SpaceIndex) (v : Fermion 2) : originalTrialK M a i v = ∑ b : Fin 3, ∑ c : Fin 3, ∑ α : SpinIndex, ∑ β : SpinIndex,
    ((FCP.BFSSSU2.epsilon3 a b c : ℂ) * ((M).gamma i α β : ℂ) * Complex.I) • (M).theta α b ((M).theta β c v) := by
  rw [FCP.BFSSFixed52SeedKBinding.originalTrialK_signed]
  unfold FCP.BFSSFixed52SeedKBinding.spinPair
  simp only [_root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp, Finset.smul_sum, smul_smul, mul_assoc]

/-- The scalar in front of each term. -/
theorem scalar (e : ℝ) (x g : ℝ) : Complex.I / 2 * ((-(Real.sqrt 2 * -e * x * g) : ℝ) : ℂ) = ((1 / Real.sqrt 2 * x : ℝ) : ℂ) * ((e : ℂ) * (g : ℂ) * Complex.I) := by
  have h : (Real.sqrt 2 : ℝ) / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff two_ne_zero (by positivity), Real.mul_self_sqrt (by norm_num), one_mul]
  rw [← h]; push_cast; ring

/-- **The original field is `coreY`.** -/
theorem field_eq (x : Boson 2) (v : Fermion 2) : Y x v = coreY (fun a i => (originalTrialK M a i).restrictScalars ℝ) (trialCoordinates x) v := by
  have h1 : coreY (fun a i => (originalTrialK M a i).restrictScalars ℝ) (trialCoordinates x) v =
      ∑ C : Fin 3, ∑ j : SpaceIndex, ∑ b : Fin 3, ∑ c : Fin 3, ∑ α : SpinIndex, ∑ β : SpinIndex,
        (((1 / Real.sqrt 2 * x (j, C) : ℝ) : ℂ) * ((FCP.BFSSSU2.epsilon3 C b c : ℂ) * ((M).gamma j α β : ℂ) * Complex.I)) • (M).theta α b ((M).theta β c v) := by
    unfold coreY coreZ
    simp only [_root_.smul_apply, _root_.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun j _ => ?_
    change (1 / Real.sqrt 2 : ℝ) • (x (j, C)) • originalTrialK M C j v = _
    rw [smul_smul, K_apply, ← Complex.coe_smul]
    simp only [Finset.smul_sum, smul_smul]
  have h2 : Y x v = ∑ α : SpinIndex, ∑ b : Fin 3, ∑ β : SpinIndex, ∑ c : Fin 3, ∑ j : SpaceIndex, ∑ C : Fin 3,
        (((1 / Real.sqrt 2 * x (j, C) : ℝ) : ℂ) * ((FCP.BFSSSU2.epsilon3 C b c : ℂ) * ((M).gamma j α β : ℂ) * Complex.I)) • (M).theta α b ((M).theta β c v) := by
    rw [FCP.CoreHamiltonian.field_apply]
    simp only [Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun c _ => ?_
    unfold FCP.CoreHamiltonian.freq
    have h3 : ((-∑ j : SpaceIndex, ∑ C : ColorIndex 2, (M).structureConstant c b C * x (j, C) * (M).gamma j α β : ℝ) : ℂ) =
        ∑ j : SpaceIndex, ∑ C : Fin 3, ((-(Real.sqrt 2 * -(FCP.BFSSSU2.epsilon3 C b c) * x (j, C) * (M).gamma j α β) : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [FCP.FrozenSource.paired_structureConstant, ← eps_flip C b c]; push_cast; ring
    change (Complex.I / 2 * ((-∑ j : SpaceIndex, ∑ C : ColorIndex 2, (M).structureConstant c b C * x (j, C) * (M).gamma j α β : ℝ) : ℂ)) • _ = _
    rw [h3, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [scalar]
  rw [h1, h2, reorder]

/-- The powers of the field on a vector are the cores of the family `S`. -/
theorem pow_eq (x : Boson 2) (v : Fermion 2) (p : ℕ) : (Y x ^ p) v = originalTrialCore M v .S p x := by
  have h : Y x = coreY (fun a i => (originalTrialK M a i).restrictScalars ℝ) (trialCoordinates x) := ContinuousLinearMap.ext (field_eq x)
  rw [h]
  change _ = (coreY (fun a i => (originalTrialK M a i).restrictScalars ℝ) (trialCoordinates x) ^ p * 1) v
  rw [mul_one]

/-- A polynomial of the field on the seed. -/
def Z (q : ℝ[X]) (x : Boson 2) : Fermion 2 := aeval (Y x) q s₀

theorem Z_eq (q : ℝ[X]) (x : Boson 2) : Z q x = ∑ p ∈ q.support, q.coeff p • originalTrialCore M s₀ .S p x := by
  unfold Z
  rw [aeval_eq_sum_range, _root_.sum_apply]
  simp only [_root_.smul_apply, pow_eq]
  exact (q.sum_over_range' (f := fun p c => c • originalTrialCore M s₀ .S p x) (fun p => zero_smul ℝ _) _ (Nat.lt_succ_self _)).symm

/-- **Gauge covariance.** -/
theorem Z_gauge (q : ℝ[X]) (g : GaugeGroup 2) (x : Boson 2) : (G).fermion g (Z q x) = Z q ((G).boson g x) := by
  have hr : ∀ (c : ℝ) (v : Fermion 2), (G).fermion g (c • v) = c • (G).fermion g v := fun c v => by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [Z_eq, Z_eq, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [hr, FCP.BFSSFixed52ActualCoreBinding.originalSeedCore_actualGauge_forward]

/-- **Rotation covariance** in the eight planes `(i, 8)`, every angle. -/
theorem Z_plane (q : ℝ[X]) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) :
    (FCP.BFSSP3AuxHardyG18G.planeUnitary M i t : Fermion 2 →L[ℂ] Fermion 2) (Z q (FCP.BFSSP3AuxHardyG18HBD8.orbitalPlaneIsometry i t x)) = Z q x := by
  rw [Z_eq, Z_eq, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul, FCP.BFSSFixed52Independent.original_fixed52_all_families_plane_of_seed_fixed i hi t x p .S (FCP.BFSSFixed52Independent.original_fixed52_planeUnitary_fixed i hi t)]

#print axioms field_eq
#print axioms Z_gauge
#print axioms Z_plane
end
end FCP.FieldPowers
