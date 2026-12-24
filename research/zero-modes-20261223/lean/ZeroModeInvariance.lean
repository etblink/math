import WeakRotation
import PairingDerivative
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD67BHighestSpinorCoreGenerator
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF2OriginalCommonSquare

/-! LOCAL CANDIDATE, not qualified. For the original paired SU(2) model, every vector in the domain of the physical Hamiltonian
with `H u = 0` is fixed by the whole compact group of paired rotations. It does not say that such a nonzero vector exists, that
it is unique, or that zero is isolated in the spectrum. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.ZeroModeInvariance
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD24 FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD63 FCP.BFSSP3AuxHardyG18HBD64
open FCP.BFSSP3AuxHardyG18HBD66B FCP.BFSSP3AuxHardyG18HBD67B
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open scoped Matrix.Norms.Operator

attribute [local irreducible] pairedAlgebraData planeK FCP.CoreRotation.rotation

/-! ### The infinitesimal generator is `i J_{i8}`. -/

theorem velocity_eq (i : SpaceIndex) (hi : i ≠ 8) (x : Boson 2) : orbitalVelocity i x = nonStarOrbitalVelocity i 8 x := by
  apply PiLp.ext
  rintro ⟨k, c⟩
  rw [orbitalVelocity_apply]
  change _ = if k = i then -x (8, c) else if k = 8 then x (i, c) else 0
  simp only [realSpatialPlaneGenerator, Matrix.sub_apply, Matrix.single_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h1 : k = i
  · subst h1; simp [Ne.symm hi]
  · by_cases h2 : k = 8
    · subst h2; simp [hi, Ne.symm hi]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem fiber_eq (i : SpaceIndex) (hi : i ≠ 8) (v : Fermion 2) :
    planeK pairedAlgebraData i v = (1 / 4 : ℂ) • FCP.CoreEstimate.fiberQuadratic pairedAlgebraData i 8 v := by
  rw [pairedPlaneK_eq_colorQuadratic]
  simp only [originalColorQuadratic, FCP.CoreEstimate.fiberQuadratic, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum,
    smul_smul, Matrix.of_apply, pairedAlgebraData_theta]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [sourceSpinPlaneGenerator, pairedAlgebraData.sourceGammaTwo_eq_mul i 8 hi]
  change (↑(((1 / 2 : ℝ) * (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8) β β') / 2) : ℂ) = _
  push_cast
  ring

theorem generator_eq (i : SpaceIndex) (hi : i ≠ 8) (f : SmoothCore 2) (x : Boson 2) :
    planeK pairedAlgebraData i (f x) + fderiv ℝ (f : Boson 2 → Fermion 2) x (orbitalVelocity i x) =
      (Complex.I • FCP.CoreRotation.rotation pairedAlgebraData i 8 f) x := by
  change _ = Complex.I • FCP.CoreRotation.rotation pairedAlgebraData i 8 f x
  rw [velocity_eq i hi, nonStarOrbitalDerivative_eq_coordinateSum i 8 hi, fiber_eq i hi, FCP.CoreEstimate.rotation_apply,
    smul_sub, smul_smul, smul_smul, add_comm, sub_eq_add_neg, ← neg_smul]
  congr 1
  · rw [mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  · congr 1
    linear_combination (1 / 4 : ℂ) * Complex.I_mul_I

/-! ### One-parameter group. -/

theorem exp_add_op {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (K : A) (s t : ℝ) :
    NormedSpace.exp (((s + t : ℝ) : ℂ) • K) = NormedSpace.exp ((s : ℂ) • K) * NormedSpace.exp ((t : ℂ) • K) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [Complex.ofReal_add, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl K).smul_left _).smul_right _)

private theorem completeOp (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] :
    CompleteSpace (H →L[ℂ] H) := ContinuousLinearMap.instCompleteSpace

private theorem euclideanOp_complete (n : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) := PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  exact completeOp (EuclideanSpace ℂ (Fin n))

private theorem op_add (K : Fermion 2 →L[ℂ] Fermion 2) (s t : ℝ) :
    NormedSpace.exp (((s + t : ℝ) : ℂ) • K) = NormedSpace.exp ((s : ℂ) • K) * NormedSpace.exp ((t : ℂ) • K) := by
  let : CompleteSpace (Fermion 2 →L[ℂ] Fermion 2) := euclideanOp_complete (2 ^ (8 * colorDim 2))
  exact exp_add_op K s t

theorem planeUnitary_add (i : SpaceIndex) (s t : ℝ) : planeUnitary pairedAlgebraData i (s + t) =
    planeUnitary pairedAlgebraData i s * planeUnitary pairedAlgebraData i t :=
  Subtype.ext (op_add (planeK pairedAlgebraData i) s t)

theorem fiber_add (i : SpaceIndex) (s t : ℝ) (v : Fermion 2) : planeFiber pairedAlgebraData i (s + t) v =
    planeFiber pairedAlgebraData i s (planeFiber pairedAlgebraData i t v) := by
  unfold planeFiber
  rw [planeUnitary_add, map_mul]
  rfl

theorem spatial_add (i : SpaceIndex) (s t : ℝ) : realSpatialPlaneRotation i (s + t) =
    realSpatialPlaneRotation i s * realSpatialPlaneRotation i t := by
  unfold realSpatialPlaneRotation
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

theorem orbital_add (i : SpaceIndex) (s t : ℝ) (x : Boson 2) :
    orbitalPlaneIsometry i (s + t) x = orbitalPlaneIsometry i t (orbitalPlaneIsometry i s x) := by
  apply PiLp.ext
  rintro ⟨k, c⟩
  rw [orbitalPlaneIsometry_apply, orbitalPlaneIsometry_apply]
  simp only [orbitalPlaneIsometry_apply, spatial_add, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

theorem action_add (i : SpaceIndex) (s t : ℝ) (f : SmoothCore 2) (x : Boson 2) :
    pairedPlaneCoreAction i (s + t) f x = pairedPlaneCoreAction i s (pairedPlaneCoreAction i t f) x := by
  simp only [pairedPlaneCoreAction_apply]
  rw [fiber_add, orbital_add]

/-- `i J_{i8}` on the core. -/
def gen (i : SpaceIndex) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 := Complex.I • FCP.CoreRotation.rotation pairedAlgebraData i 8

theorem action_zero (i : SpaceIndex) (f : SmoothCore 2) (x : Boson 2) : pairedPlaneCoreAction i 0 f x = f x := by
  rw [pairedPlaneCoreAction_apply, planeFiber_zero_apply, orbitalCurve_zero]

theorem action_deriv_zero (i : SpaceIndex) (hi : i ≠ 8) (f : SmoothCore 2) (x : Boson 2) :
    HasDerivAt (fun t : ℝ => pairedPlaneCoreAction i t f x) (gen i f x) 0 := by
  have h := movingPlaneFiber_hasDerivAt_zero pairedAlgebraData i f x
  rw [generator_eq i hi f x] at h
  exact h

theorem action_deriv (i : SpaceIndex) (hi : i ≠ 8) (f : SmoothCore 2) (x : Boson 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pairedPlaneCoreAction i s f x) (gen i (pairedPlaneCoreAction i t f) x) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h0 := action_deriv_zero i hi (pairedPlaneCoreAction i t f) x
  have h2 := HasDerivAt.scomp_of_eq t h0 h1 (sub_self t).symm
  rw [one_smul] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change _ = pairedPlaneCoreAction i (s - t) (pairedPlaneCoreAction i t f) x
  rw [← action_add, sub_add_cancel]

/-- The generator commutes with the action. -/
theorem gen_action (i : SpaceIndex) (hi : i ≠ 8) (f : SmoothCore 2) (x : Boson 2) (t : ℝ) :
    gen i (pairedPlaneCoreAction i t f) x = pairedPlaneCoreAction i t (gen i f) x := by
  have h1 := action_deriv_zero i hi (pairedPlaneCoreAction i t f) x
  have h2 : HasDerivAt (fun s : ℝ => pairedPlaneCoreAction i s (pairedPlaneCoreAction i t f) x)
      (pairedPlaneCoreAction i t (gen i f) x) 0 := by
    let L : Fermion 2 →L[ℝ] Fermion 2 :=
      ((planeFiber pairedAlgebraData i t).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    have h3 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (action_deriv_zero i hi f (orbitalPlaneIsometry i t x))
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change pairedPlaneCoreAction i s (pairedPlaneCoreAction i t f) x = pairedPlaneCoreAction i t (pairedPlaneCoreAction i s f) x
    rw [← action_add, ← action_add, add_comm]
  exact h1.unique h2

/-! ### Integration to the group. -/

theorem plane_pairing (i : SpaceIndex) (hi : i ≠ 8) (ψ : FullL2 2)
    (hψ : ∀ φ : SmoothCore 2, inner ℂ (coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i 8 φ)) ψ = 0) (t : ℝ)
    (φ : SmoothCore 2) : inner ℂ (coreToL2 (pairedPlaneCoreAction i t φ)) ψ = inner ℂ (coreToL2 φ) ψ := by
  obtain ⟨R, -, hR⟩ := FCP.WeakRotation.core_bounded_support (gen i φ)
  obtain ⟨C, hC⟩ := (gen i φ).hasCompactSupport.exists_bound_of_continuous (gen i φ).continuous
  have e : ∀ s x, gen i (pairedPlaneCoreAction i s φ) x =
      planeFiber pairedAlgebraData i s (gen i φ (orbitalPlaneIsometry i s x)) := fun s x => by
    rw [gen_action i hi, pairedPlaneCoreAction_apply]
  have h := FCP.PairingDerivative.pairing_constant (fun s => pairedPlaneCoreAction i s φ)
    (fun s => gen i (pairedPlaneCoreAction i s φ)) ψ C R (fun s x => action_deriv i hi φ x s)
    (fun s x => by rw [e, LinearIsometryEquiv.norm_map]; exact hC _)
    (fun s x hx => by
      rw [← LinearIsometryEquiv.norm_map (orbitalPlaneIsometry i s) x]
      refine hR _ fun h0 => hx ?_
      rw [e, h0, map_zero])
    (fun s => by
      change inner ℂ (coreToL2 (Complex.I • FCP.CoreRotation.rotation pairedAlgebraData i 8 (pairedPlaneCoreAction i s φ))) ψ = 0
      rw [map_smul, inner_smul_left, hψ, mul_zero]) t
  have h0 : pairedPlaneCoreAction i 0 φ = φ := DFunLike.ext _ _ fun x => action_zero i φ x
  rwa [h0] at h

theorem plane_fixed (i : SpaceIndex) (hi : i ≠ 8) (ψ : FullL2 2)
    (hψ : ∀ φ : SmoothCore 2, inner ℂ (coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i 8 φ)) ψ = 0) (t : ℝ) :
    pairedPlaneL2Action i t ψ = ψ := by
  have h : ∀ φ : SmoothCore 2, inner ℂ (coreToL2 φ) ((pairedPlaneL2Action i t).symm ψ - ψ) = 0 := fun φ => by
    rw [inner_sub_right, ← LinearIsometryEquiv.inner_map_map (pairedPlaneL2Action i t) (coreToL2 φ),
      LinearIsometryEquiv.apply_symm_apply, pairedPlaneL2Action_core, plane_pairing i hi ψ hψ, sub_self]
  have h0 : (pairedPlaneL2Action i t).symm ψ - ψ = 0 :=
    (coreToL2_dense (N := 2)).eq_zero_of_inner_right (𝕜 := ℂ) h
  rw [← (LinearIsometryEquiv.symm_apply_eq _).mp (sub_eq_zero.mp h0)]

theorem group_fixed (ψ : FullL2 2) (hψ : ∀ i : SpaceIndex, i ≠ 8 → ∀ φ : SmoothCore 2,
      inner ℂ (coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i 8 φ)) ψ = 0) :
    pairedRotationHaarProjection ψ = ψ := by
  have step : ∀ s : PairedPlaneStep, pairedPlaneStepAction s ψ = ψ := fun s => by
    have h := plane_fixed s.1.val s.1.property ψ (hψ s.1.val s.1.property) s.2.1
    unfold pairedPlaneStepAction
    split_ifs
    · exact (LinearIsometryEquiv.symm_apply_eq _).mpr h.symm
    · exact h
  have word : ∀ w : List PairedPlaneStep, pairedPlaneWordAction w ψ = ψ := fun w => by
    induction w with
    | nil => rfl
    | cons s w ih =>
      change pairedPlaneStepAction s (pairedPlaneWordAction w ψ) = ψ
      rw [ih, step]
  have hfix : ψ ∈ pairedRotationFixedSpace := fun g => by
    have h := pairedRotationL2_orbit_mem_wordClosure g ψ ψ
    simp only [word, Set.range_const, closure_singleton, Set.mem_singleton_iff] at h
    exact congrArg Prod.fst h
  rw [← pairedRotationHaarProjection_range_eq_fixed] at hfix
  obtain ⟨v, hv⟩ := hfix
  have hv' : pairedRotationHaarProjection v = ψ := hv
  rw [← hv', pairedRotationHaarProjection_idempotent]

/-! ### Zero modes. -/

/-- `H u = 0` puts `(u, 0)` in the closed graph of the sixteen original charges. -/
theorem zero_mode_graph (u : (originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData).domain)
    (hu : originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData u = 0) :
    (((u : pairedGaugeData.physicalSpace) : FullL2 2), (0 : SpinIndex → FullL2 2)) ∈
      pairedAlgebraData.fullClosedGraph := by
  let T := originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
  have hd := FCP.BFSSCSQF2.source_hamiltonian_domain_le pairedAlgebraData pairedGaugeData u.property
  let v : T.domain := ⟨(u : pairedGaugeData.physicalSpace), hd⟩
  have hw := (originalMinimalPhysicalNormalizedHamiltonian_weakForm_iff pairedAlgebraData pairedGaugeData v 0).mpr
    ⟨u.property, hu.symm⟩ v
  rw [inner_zero_left] at hw
  have hT : T v = 0 := by
    have h2 := (mul_eq_zero.mp hw.symm).resolve_left (by norm_num)
    exact inner_self_eq_zero.mp h2
  have hg : ((v : pairedGaugeData.physicalSpace), T v) ∈
      originalMinimalPhysicalHilbertChargeGraph pairedAlgebraData pairedGaugeData := by
    rw [← originalMinimalPhysicalHilbertChargeColumn_graph_eq]
    exact T.mem_graph v
  rw [originalMinimalPhysicalHilbertChargeGraph_mem_iff, hT, map_zero] at hg
  exact originalMinimalClosedGraph_le_full pairedAlgebraData pairedGaugeData hg

/-- **Every physical zero mode is rotation invariant.** -/
theorem zero_mode_rotation_invariant
    (u : (originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData).domain)
    (hu : originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData u = 0) :
    pairedRotationHaarProjection ((u : pairedGaugeData.physicalSpace) : FullL2 2) =
      ((u : pairedGaugeData.physicalSpace) : FullL2 2) :=
  group_fixed _ fun _ hi φ => FCP.WeakRotation.closedGraph_weak_rotation_zero pairedAlgebraData hi _ (zero_mode_graph u hu) φ

#print axioms generator_eq
#print axioms group_fixed
#print axioms zero_mode_graph
#print axioms zero_mode_rotation_invariant
end
end FCP.ZeroModeInvariance
