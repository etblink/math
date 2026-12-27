import ModuleAction
import CoreHamiltonian
import ClassBound

/-! LOCAL CANDIDATE, not qualified. Obligation D7 of `PROOF_OBLIGATION_ODD`, second part: covariance of the energy density under the original plane rotations, at every point and for the field along a colour vector.

The fermion field is not computed. The averaged square of the charges is covariant, and so is the Laplacian; what is left is potential plus field. Under `x ↦ 2x` the potential grows by 16 and the field by 2, so each is covariant by itself. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.PlaneCovariance
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD12 FCP.BFSSP3AuxHardyG18HBD19 FCP.ZeroModeInvariance FCP.ValleyForm
open FCP.BFSSP3AuxHardyG18G (planeFiber)
local notation "M" => pairedAlgebraData
local notation "U" => pairedPlaneCoreAction

attribute [local irreducible] pairedAlgebraData

/-- Two orthogonal sums contract. -/
theorem contract {n V : Type*} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V] {S : Matrix n n ℝ} (hS : S * S.transpose = 1) (T : n → n → V) :
    ∑ a, ∑ v, ((S v a : ℝ) : ℂ) • ∑ m, ((S m a : ℝ) : ℂ) • T v m = ∑ v, T v v := by
  have h : ∀ v m, ∑ a, S v a * S m a = if v = m then 1 else 0 := fun v m => by
    have := congrFun (congrFun hS v) m
    rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h2 : ∀ m, ∑ a, (((S v a : ℝ) : ℂ) * ((S m a : ℝ) : ℂ)) • T v m = if v = m then T v m else 0 := fun m => by
    rw [← Finset.sum_smul]
    have := h v m
    have h3 : ∑ a, ((S v a : ℝ) : ℂ) * ((S m a : ℝ) : ℂ) = if v = m then 1 else 0 := by
      rw [← Finset.sum_congr rfl fun a _ => Complex.ofReal_mul (S v a) (S m a), ← Complex.ofReal_sum, this]; split_ifs <;> simp
    rw [h3]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => h2 m, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ v)]

theorem twice {n V : Type*} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V] {S : Matrix n n ℝ} (hS : S * S.transpose = 1) (Q : n → V →ₗ[ℂ] V) (T : V →ₗ[ℂ] V) (h : ∀ a f, T (Q a f) = ∑ v, ((S v a : ℝ) : ℂ) • Q v (T f)) (f : V) :
    T (∑ a, Q a (Q a f)) = ∑ a, Q a (Q a (T f)) := by
  rw [map_sum, ← contract hS fun v m => Q v (Q m (T f))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => map_smul _ _ _)

theorem norms {n V F : Type*} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {S : Matrix n n ℝ} (hS : S * S.transpose = 1) (Q : n → V →ₗ[ℂ] V) (T : V →ₗ[ℂ] V) (h : ∀ a f, T (Q a f) = ∑ v, ((S v a : ℝ) : ℂ) • Q v (T f)) (ev : V →ₗ[ℂ] F) (f : V) :
    ∑ a, ‖ev (T (Q a f))‖ ^ 2 = ∑ a, ‖ev (Q a (T f))‖ ^ 2 := by
  have hT : S.transpose * S.transpose.transpose = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hS
  rw [← FCP.ValleyChart.orth_sum_sq (𝕜 := ℂ) hT fun l => ev (Q l (T f))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h, map_sum]
  exact congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun m _ => map_smul _ _ _)

theorem twice' {n V : Type*} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V] {S : Matrix n n ℝ} (hS : S * S.transpose = 1) (Q : n → V →ₗ[ℂ] V) (T : V ≃ₗ[ℂ] V) (h : ∀ a f, T (Q a f) = ∑ v, ((S v a : ℝ) : ℂ) • Q v (T f)) (f : V) :
    T (∑ a, Q a (Q a f)) = ∑ a, Q a (Q a (T f)) := twice hS Q T.toLinearMap h f

theorem charge_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (a : SpinIndex) (f : SmoothCore 2) : U i t ((M).charge a f) = ∑ v : SpinIndex, (((realSpinPlaneRotation M i t v a : ℝ)) : ℂ) • (M).charge v (U i t f) := pairedCharge_covariance i hi t a f

/-- The averaged square of the charges is covariant. -/
theorem square_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (f : SmoothCore 2) : U i t (∑ α, (M).charge α ((M).charge α f)) = ∑ α, (M).charge α ((M).charge α (U i t f)) :=
  twice' (realSpinPlaneRotation_orthogonal M i t).2 (M).charge (U i t) (charge_covariance i hi t) f

/-- The Laplacian is covariant. -/
theorem laplace_covariance (i : SpaceIndex) (t : ℝ) (C : ColorIndex 2) (f : SmoothCore 2) : (U i t).toLinearMap (∑ k, coordinateDerivative (N := 2) k C (coordinateDerivative k C f)) = ∑ k, coordinateDerivative k C (coordinateDerivative k C ((U i t).toLinearMap f)) :=
  twice (realSpatialPlaneRotation_orthogonal i t).2 (fun k => coordinateDerivative (N := 2) k C) (U i t).toLinearMap (fun k => pairedPlaneCoreAction_coordinateDerivative i t k C) f

theorem norm_action (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) (x : Boson 2) : ‖U i t f x‖ = ‖f (orbitalPlaneIsometry i t x)‖ := (planeFiber M i t).norm_map _

/-- The kinetic density is covariant. -/
theorem kin_covariance (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) (x : Boson 2) : ValleyForm.kin (U i t f) x = ValleyForm.kin f (orbitalPlaneIsometry i t x) := by
  unfold ValleyForm.kin
  rw [kin_eq, kin_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun C _ => ?_
  have h1 := norms (realSpatialPlaneRotation_orthogonal i t).2 (fun k => coordinateDerivative (N := 2) k C) (U i t).toLinearMap (fun k => pairedPlaneCoreAction_coordinateDerivative i t k C) (FCP.SliceField.evalAt x) f
  refine h1.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  exact congrArg (· ^ 2) (norm_action i t (coordinateDerivative (N := 2) k C f) x)

theorem remainder {V F : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F] (evx evR : V →ₗ[ℂ] F) (E : F →ₗ[ℂ] F) (T S L : V → V) (hT : ∀ g, evx (T g) = E (evR g)) {f : V} (hS : T (S f) = S (T f)) (hL : T (L f) = L (T f)) {r1 r2 : F}
    (a1 : (1 / 16 : ℝ) • evR (S f) = -(1 / 2 : ℝ) • evR (L f) + r1) (a2 : (1 / 16 : ℝ) • evx (S (T f)) = -(1 / 2 : ℝ) • evx (L (T f)) + r2) : E r1 = r2 := by
  have hr : ∀ (c : ℝ) y, E (c • y) = c • E y := fun c y => by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have h1 := congrArg E a1
  rw [hr, map_add, hr, ← hT, ← hT, hS, hL, a2] at h1
  exact (add_left_cancel h1).symm

section General
variable {N : ℕ}
/-- Evaluation at a point. -/
def ev (x : Boson N) : SmoothCore N →ₗ[ℂ] Fermion N where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_sum {ι : Type*} [Fintype ι] (g : ι → SmoothCore N) (x : Boson N) : ev x (∑ i, g i) = ∑ i, g i x := map_sum (ev x) g Finset.univ

/-- The Laplacian. -/
def lap (f : SmoothCore N) : SmoothCore N := ∑ C : ColorIndex N, ∑ k : SpaceIndex, coordinateDerivative k C (coordinateDerivative k C f)

/-- Sum of the squares of the charges. -/
def sqr (A : AlgebraData N) (f : SmoothCore N) : SmoothCore N := ∑ α : SpinIndex, A.charge α (A.charge α f)

theorem lap_apply (f : SmoothCore N) (x : Boson N) : ev x (lap f) = ∑ p : SpaceIndex × ColorIndex N, coordinateDerivative p.1 p.2 (coordinateDerivative p.1 p.2 f) x := by
  unfold lap; rw [ev_sum, Fintype.sum_prod_type_right]; exact Finset.sum_congr rfl fun C _ => ev_sum (fun k => coordinateDerivative k C (coordinateDerivative k C f)) x

theorem sqr_apply (A : AlgebraData N) (f : SmoothCore N) (x : Boson N) : ev x (sqr A f) = ∑ α : SpinIndex, A.charge α (A.charge α f) x := by
  unfold sqr; exact ev_sum _ x

/-- Potential and field at a point, applied to a vector. -/
def rest (A : AlgebraData N) (x : Boson N) (z : Fermion N) : Fermion N := A.deformedBosonicPotential 1 0 x • z + A.deformedFermionField 1 0 x z

theorem averaged (A : AlgebraData N) (f : SmoothCore N) (x : Boson N) : (1 / 16 : ℝ) • ev x (sqr A f) = -(1 / 2 : ℝ) • ev x (lap f) + rest A x (f x) := by
  rw [lap_apply, sqr_apply]
  exact (FCP.PointwiseHamiltonian.averaged_square A f x).trans (add_assoc _ _ _)
end General

theorem lap_cov (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) : U i t (lap f) = lap (U i t f) := by
  unfold lap; rw [map_sum]; exact Finset.sum_congr rfl fun C _ => laplace_covariance i t C f

theorem sqr_general {N : ℕ} (A : AlgebraData N) (T : SmoothCore N ≃ₗ[ℂ] SmoothCore N) {S : Matrix SpinIndex SpinIndex ℝ} (hS : S * S.transpose = 1) (h : ∀ (a : SpinIndex) f, T (A.charge a f) = ∑ v : SpinIndex, ((S v a : ℝ) : ℂ) • A.charge v (T f)) (f : SmoothCore N) : T (sqr A f) = sqr A (T f) := by
  unfold sqr; exact twice' hS A.charge T h f

theorem sqr_cov (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) : ∀ f : SmoothCore 2, U i t (sqr M f) = sqr M (U i t f) :=
  sqr_general M (U i t) (realSpinPlaneRotation_orthogonal M i t).2 (charge_covariance i hi t)

/-- Every fermion vector is a value of a core function at a given point. -/
theorem value {N : ℕ} (x : Boson N) (z : Fermion N) : ∃ f : SmoothCore N, f x = z := by
  let b : ContDiffBump x := default
  refine ⟨⟨fun y => b y • z, b.contDiff.smul contDiff_const, b.hasCompactSupport.smul_right, fun _ _ => trivial⟩, ?_⟩
  change b x • z = z
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul]

/-- **What is left over the Laplacian is covariant**, for an action `T` on core functions with fibre map `E` over `x ↦ y`. -/
theorem rest_general {N : ℕ} (A : AlgebraData N) (T : SmoothCore N → SmoothCore N) (E : Fermion N →ₗ[ℂ] Fermion N) {x y : Boson N} (hT : ∀ g, ev x (T g) = E (ev y g)) (hS : ∀ f, T (sqr A f) = sqr A (T f)) (hL : ∀ f, T (lap f) = lap (T f)) (z : Fermion N) : E (rest A y z) = rest A x (E z) := by
  obtain ⟨f, hf⟩ := value y z
  have h1 := averaged A (T f) x
  have h2 : T f x = E z := by rw [← hf]; exact hT f
  rw [h2] at h1
  have h3 := averaged A f y
  rw [hf] at h3
  exact remainder (ev x) (ev y) E T (sqr A) lap hT (hS f) (hL f) h3 h1

/-- The fibre part of the action, as a linear map. -/
def fib (i : SpaceIndex) (t : ℝ) : Fermion 2 →ₗ[ℂ] Fermion 2 := (planeFiber M i t).toLinearEquiv.toLinearMap

theorem fib_apply (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) (x : Boson 2) : ev x (U i t f) = fib i t (ev (orbitalPlaneIsometry i t x) f) := rfl

theorem rest_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) (z : Fermion 2) : fib i t (rest M (orbitalPlaneIsometry i t x) z) = rest M x (fib i t z) :=
  rest_general M (U i t) (fib i t) (fun g => fib_apply i t g x) (sqr_cov i hi t) (lap_cov i t) z

theorem field_two (x : Boson 2) (z : Fermion 2) : (M).deformedFermionField 1 0 ((2 : ℝ) • x) z = (2 : ℂ) • (M).deformedFermionField 1 0 x z := by
  have h : ∀ r s, FCP.CoreHamiltonian.freq ((2 : ℝ) • x) r s = 2 * FCP.CoreHamiltonian.freq x r s := fun r s => by
    unfold FCP.CoreHamiltonian.freq
    simp only [PiLp.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun C _ => by ring)
  rw [FCP.CoreHamiltonian.field_apply, FCP.CoreHamiltonian.field_apply, smul_comm (2 : ℂ)]
  refine congrArg _ ?_
  simp only [Finset.smul_sum, h, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_smul]

theorem potential_two (x : Boson 2) : V ((2 : ℝ) • x) = 16 * V x := by
  have h : ∀ y : Boson 2, V y = FCP.RotationalEnergyBound.potential (FCP.RotationalSourceBinding.colourVector y) := FCP.RotationalSourceBinding.source_potential
  rw [h, h]
  unfold FCP.RotationalEnergyBound.potential FCP.RotationalSourceBinding.colourVector
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Separation by degree. -/
theorem separate {F : Type*} [AddCommGroup F] [Module ℂ F] {a b : ℝ} {w p q : F} (h1 : (a : ℂ) • w + p = (b : ℂ) • w + q) (h2 : ((16 * a : ℝ) : ℂ) • w + (2 : ℂ) • p = ((16 * b : ℝ) : ℂ) • w + (2 : ℂ) • q) : (a : ℂ) • w = (b : ℂ) • w ∧ p = q := by
  have h3 : ((a : ℂ) - b) • w = 0 := by
    have h4 : (14 : ℂ) • (((a : ℂ) - b) • w) = 0 := by
      have h5 := congrArg (fun y : F => (2 : ℂ) • y) h1
      simp only [smul_add] at h5
      have h6 : ((16 * a : ℝ) : ℂ) • w + (2 : ℂ) • p - ((2 : ℂ) • (a : ℂ) • w + (2 : ℂ) • p) = ((16 * b : ℝ) : ℂ) • w + (2 : ℂ) • q - ((2 : ℂ) • (b : ℂ) • w + (2 : ℂ) • q) := by rw [h2, h5]
      rw [← sub_eq_zero] at h6
      rw [← h6]; push_cast; module
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have h4 : (a : ℂ) • w = (b : ℂ) • w := by rwa [sub_smul, sub_eq_zero] at h3
  exact ⟨h4, by rw [h4] at h1; exact add_left_cancel h1⟩

theorem rest_split (x : Boson 2) (z : Fermion 2) : rest M x z = ((V x : ℝ) : ℂ) • z + (M).deformedFermionField 1 0 x z := by
  unfold rest; rw [Complex.coe_smul]

theorem rest_two (x : Boson 2) (z : Fermion 2) : rest M ((2 : ℝ) • x) z = ((16 * V x : ℝ) : ℂ) • z + (2 : ℂ) • (M).deformedFermionField 1 0 x z := by
  rw [rest_split, potential_two, field_two]

theorem push {F : Type*} [AddCommGroup F] [Module ℂ F] (E : F →ₗ[ℂ] F) {r r' z b b' : F} {a a' : ℂ} (h : E r = r') (h1 : r = a • z + b) (h2 : r' = a' • E z + b') : a • E z + E b = a' • E z + b' := by
  rw [← h2, ← h, h1, map_add, map_smul]

theorem both (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) (z : Fermion 2) : ((V (orbitalPlaneIsometry i t x) : ℝ) : ℂ) • fib i t z = ((V x : ℝ) : ℂ) • fib i t z ∧
    fib i t ((M).deformedFermionField 1 0 (orbitalPlaneIsometry i t x) z) = (M).deformedFermionField 1 0 x (fib i t z) := by
  have h1 := push (fib i t) (rest_covariance i hi t x z) (rest_split _ _) (rest_split _ _)
  have hR : orbitalPlaneIsometry i t ((2 : ℝ) • x) = (2 : ℝ) • orbitalPlaneIsometry i t x := map_smul _ _ _
  have h3 := rest_covariance i hi t ((2 : ℝ) • x) z
  rw [hR] at h3
  have h2 := push (fib i t) h3 (rest_two _ _) (rest_two _ _)
  rw [map_smul] at h2
  exact separate h1 h2

/-- **The original field is covariant on every fermion vector.** -/
theorem field_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) (z : Fermion 2) : fib i t ((M).deformedFermionField 1 0 (orbitalPlaneIsometry i t x) z) = (M).deformedFermionField 1 0 x (fib i t z) := (both i hi t x z).2

theorem potential_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) : V (orbitalPlaneIsometry i t x) = V x := by
  have hz := FCP.BFSSOriginalGaugeVacuumOP2C.originalFermionVacuum_ne_zero
  have h1 : fib i t FCP.BFSSSU2GaugeG4B.fermionVacuum ≠ 0 := fun h => hz ((planeFiber M i t).toLinearEquiv.map_eq_zero_iff.mp h)
  exact_mod_cast smul_left_injective ℂ h1 (both i hi t x _).1

/-- The point `u ⊗ n` turns with `u`. -/
theorem valley_turn (i : SpaceIndex) (t : ℝ) (n : Fin 3 → ℝ) (x : Boson 2) : orbitalPlaneIsometry i t (FCP.FrameField.valley 1 (along n x) n) = FCP.FrameField.valley 1 (along n (orbitalPlaneIsometry i t x)) n := by
  apply PiLp.ext; rintro ⟨k, a⟩
  rw [orbitalPlaneIsometry_apply]
  change ∑ l, realSpatialPlaneRotation i t l k * (1 * (∑ b : Fin 3, x (l, b) * n b) * n a) = 1 * (∑ b : Fin 3, orbitalPlaneIsometry i t x (k, b) * n b) * n a
  simp only [orbitalPlaneIsometry_apply, one_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem test_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (y : Boson 2) (z : Fermion 2) : fieldTest y (fib i t z) = fieldTest (orbitalPlaneIsometry i t y) z := by
  unfold fieldTest
  have h := field_covariance i hi t y z
  refine (congrArg (inner ℂ (fib i t z)) h.symm).trans ?_
  exact (planeFiber M i t).inner_map_map _ _

/-- **The energy density with the field along `n` is covariant.** -/
theorem density_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (n : Fin 3 → ℝ) (f : SmoothCore 2) (x : Boson 2) : density n (U i t f) x = density n f (orbitalPlaneIsometry i t x) := by
  have h : fieldAlong n (U i t f) x = fieldAlong n f (orbitalPlaneIsometry i t x) := by
    unfold fieldAlong
    rw [← valley_turn, ← test_covariance i hi]; rfl
  unfold density
  rw [kin_covariance, h, norm_action, potential_covariance i hi]

#print axioms rest_covariance
#print axioms field_covariance
#print axioms potential_covariance
#print axioms density_covariance
end
end FCP.PlaneCovariance
