import HeavyNonzero
import MixedVectors
import OAI.MathematicalPhysics.BFSS.CovariantFields
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD19PairedChargeCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD20PairedPlaneL2Action

/-! LOCAL CANDIDATE, not qualified. The mixed-type multiplier for the original algebra data on the original smooth core.

`Φ D m z w = r² A_{m+1}` with `A_m = Σ_j Σ_ab Alt(γ^jγ^zγ^w)_ab N_a N_b (zXz)^{m-1} (zX)_j`, `r N_b = principalSymbol e_b x`; so `A_m f = Φ (m-1) z w (r⁻² f)`.

* `plane_law`: the finite rotation law for the literal `pairedPlaneCoreAction`.
* `norm_law`: for a function fixed by the plane, the rotated multiplier gives the same `L²` norm.
* `highest_weight_orbit`: the equations of `(2m,1,0,0)` for the literal `rot`, and a finite-dimensional space stable under all `rot`.

Everything that multiplies operators is stated for general `N`: at `N = 2` the kernel would evaluate the dimension `2²⁴` of the fermion space. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FCP.MixedType
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.CoreRotation FCP.WeightRestriction FCP.GeneratorRelations
open FCP.BFSSP3AuxHardyG18HBD5 FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD12 FCP.BFSSP3AuxHardyG18HBD13 FCP.BFSSP3AuxHardyG18HBD20
open FCP.BFSSSU2PhysicalDomainL6G3 (SourceEnd)
open FCP.SliceTypeBound (rot rot_eq)
local notation "M" => pairedAlgebraData

/-! ### Matrices. -/

def cpx : GammaMatrix →+* Matrix SpinIndex SpinIndex ℂ := Complex.ofRealHom.mapMatrix
theorem cpx_apply (B : GammaMatrix) (a b : SpinIndex) : cpx B a b = (B a b : ℂ) := rfl
theorem cpx_smul (r : ℝ) (B : GammaMatrix) : cpx (r • B) = (r : ℂ) • cpx B := by
  ext a b; rw [cpx_apply, Matrix.smul_apply, Matrix.smul_apply, cpx_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

section General
variable {N : ℕ} (D : AlgebraData N)

/-- The original gamma matrices, with complex entries. -/
def g (k : SpaceIndex) : Matrix SpinIndex SpinIndex ℂ := cpx (D.gamma k)
/-- The spin matrix of `J_ij`: `[J_ij, θ_b] = Σ_a σ_ab θ_a`. -/
def σ (i j : SpaceIndex) : Matrix SpinIndex SpinIndex ℂ := (-(Complex.I / 2)) • cpx (D.gamma i * D.gamma j)

theorem gg_skew {i j : SpaceIndex} (hij : i ≠ j) (a b : SpinIndex) : (D.gamma i * D.gamma j) a b = -(D.gamma i * D.gamma j) b a := by
  have h : (D.gamma i * D.gamma j).transpose = -(D.gamma i * D.gamma j) := by
    rw [Matrix.transpose_mul, (D.gamma_symmetric i).eq, (D.gamma_symmetric j).eq, OAI.BFSSGamma.gamma_anti D.gamma D.gamma_clifford hij.symm]
  exact congrFun (congrFun h b) a

theorem σ_skew {i j : SpaceIndex} (hij : i ≠ j) : (σ D i j).transpose = -σ D i j := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, σ, Matrix.smul_apply, Matrix.smul_apply, cpx_apply, cpx_apply, gg_skew D hij b a, smul_eq_mul, smul_eq_mul, Complex.ofReal_neg]; ring

theorem σ_gamma {i j : SpaceIndex} (hij : i ≠ j) (k : SpaceIndex) : σ D i j * g D k - g D k * σ D i j = (if k = i then Complex.I • g D j else 0) - (if k = j then Complex.I • g D i else 0) := by
  have e := congrArg cpx (FCP.RotationAlgebra.gamma_rotation D.gamma_clifford hij k)
  rw [map_sub, map_mul cpx (D.gamma i * D.gamma j) (D.gamma k), map_mul cpx (D.gamma k) (D.gamma i * D.gamma j)] at e
  unfold σ g
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, e, map_sub]
  have c : (-(Complex.I / 2)) * ((2 : ℝ) : ℂ) = -Complex.I := by push_cast; ring
  split_ifs with h1 h2 h2
  · exact absurd (h2.symm.trans h1) hij
  · rw [map_zero, sub_zero, zero_sub, cpx_smul, smul_smul, c, neg_smul]
  · rw [map_zero, zero_sub, sub_zero, cpx_smul, smul_neg, smul_smul, c, neg_smul, neg_neg]
  · rw [map_zero, sub_self, smul_zero]

/-! ### The operators on the original core. -/

/-- `r N_b`, with the literal coordinates and Majoranas of the source. -/
def K (b : SpinIndex) : Module.End ℂ (SmoothCore N) := slashV (V := SmoothCore N) (g D) (coord (N := N)) (majorana D) b
/-- `r² A_{m+1}`. -/
def Φ (m : ℕ) (z w : SpaceIndex → ℂ) : Module.End ℂ (SmoothCore N) := mixedV (V := SmoothCore N) (g D) (coord (N := N)) (majorana D) m z w

/-- The finite law for any operator that moves the literal coordinates and Majoranas by matrices. -/
theorem core_finite (T : Module.End ℂ (SmoothCore N)) {S : Matrix SpaceIndex SpaceIndex ℂ} {s : Matrix SpinIndex SpinIndex ℂ} (hX : ∀ k A f, T (coord (N := N) k A f) = ∑ l, S l k • coord (N := N) l A (T f))
    (hθ : ∀ b A f, T (majorana D b A f) = ∑ a, s a b • majorana D a A (T f)) (h1 : S * S.transpose = 1) (h2 : S.transpose * S = 1) (h3 : s.transpose * s = 1) (h4 : ∀ l, s.transpose * g D l = ∑ i, S l i • (g D i * s.transpose))
    (m : ℕ) (z w : SpaceIndex → ℂ) (f : SmoothCore N) : T (Φ D m z w f) = Φ D m (S.mulVec z) (S.mulVec w) (T f) :=
  finite_law (V := SmoothCore N) hX hθ h1 h2 h3 h4 m z w f

/-- A spinor commutator applied to a vector, with the transposed coefficient. -/
theorem eval_spin {V : Type*} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {q : SpinIndex → Module.End ℂ V} {B : GammaMatrix} {b : SpinIndex} (hB : ∀ a, B b a = -B a b) (h : T * q b - q b * T = (Complex.I / 2) • ∑ a, ((B b a : ℝ) : ℂ) • q a) (v : V) :
    T (q b v) = q b (T v) + ∑ a, ((-(Complex.I / 2)) • cpx B) a b • q a v := by
  have h2 := congrArg (fun S : Module.End ℂ V => S v) h
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply] at h2
  rw [sub_eq_iff_eq_add'.mp h2, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, Matrix.smul_apply, cpx_apply, hB, smul_eq_mul, Complex.ofReal_neg]; congr 1; ring

private theorem rotation_eq (i j : SpaceIndex) : FCP.RotationAlgebra.J (A := SourceEnd N) (C := ColorIndex N) D.gamma coord momentum (majorana D) i j = FCP.CoreRotation.rotation D i j := rfl

private theorem core_spin (T : SourceEnd N) (q : SpinIndex → SourceEnd N) (B : GammaMatrix) (b : SpinIndex) (hB : ∀ a, B b a = -B a b) (f : SmoothCore N)
    (h : T * q b - q b * T = (Complex.I / 2) • ∑ a, ((B b a : ℝ) : ℂ) • q a) : T (q b f) = q b (T f) + ∑ a, ((-(Complex.I / 2)) • cpx B) a b • q a f := eval_spin (V := SmoothCore N) hB h f

private theorem core_vector (T : SourceEnd N) (Y : SpaceIndex → SourceEnd N) (i j k : SpaceIndex) (f : SmoothCore N) (h : T * Y k - Y k * T = (if k = i then Complex.I • Y j else 0) - (if k = j then Complex.I • Y i else 0)) :
    T (Y k f) = Y k (T f) + ((if k = i then Complex.I • Y j f else 0) - (if k = j then Complex.I • Y i f else 0)) := FCP.HeavyNonzero.eval_vector (V := SmoothCore N) h f

/-- The generators of the core, zero on the diagonal: `SliceTypeBound.rot` for general `N`. -/
def rotN (i j : SpaceIndex) : Module.End ℂ (SmoothCore N) := gen D.gamma (coord (N := N)) (momentum (N := N)) (majorana D) i j

theorem rotN_eq {i j : SpaceIndex} (hij : i ≠ j) : rotN D i j = FCP.CoreRotation.rotation D i j := gen_eq (A := SourceEnd N) (core_relations D) hij

theorem rotN_diag (i : SpaceIndex) : rotN D i i = 0 := by
  have h1 : rotN D i i = -rotN D i i := gen_anti (A := SourceEnd N) i i
  have h2 : (2 : ℂ) • rotN D i i = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

attribute [local irreducible] FCP.CoreRotation.rotation in
/-- The original generators act on the original Majoranas as on a spinor. -/
theorem rotN_θ (i j : SpaceIndex) (hij : i ≠ j) (b : SpinIndex) (A : ColorIndex N) (f : SmoothCore N) :
    rotN D i j (majorana D b A f) = majorana D b A (rotN D i j f) + ∑ a, σ D i j a b • majorana D a A f := by
  have h := @FCP.RotationAlgebra.spin_t (SourceEnd N) (ColorIndex N) _ _ _ _ D.gamma coord momentum (majorana D) (core_relations D) i j hij b A
  rw [rotation_eq] at h
  rw [rotN_eq D hij]
  exact core_spin (FCP.CoreRotation.rotation D i j) (fun a => majorana D a A) (D.gamma i * D.gamma j) b (fun a => gg_skew D hij b a) f h

attribute [local irreducible] FCP.CoreRotation.rotation in
theorem rotN_X (i j k : SpaceIndex) (A : ColorIndex N) (f : SmoothCore N) :
    rotN D i j (coord k A f) = coord k A (rotN D i j f) + ((if k = i then Complex.I • coord j A f else 0) - (if k = j then Complex.I • coord i A f else 0)) := by
  by_cases hij : i = j
  · subst hij; rw [rotN_diag, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_self, add_zero]
  · have h := @FCP.RotationAlgebra.x_vector (SourceEnd N) (ColorIndex N) _ _ _ _ D.gamma coord momentum (majorana D) (core_relations D) i j A
    rw [rotation_eq] at h
    rw [rotN_eq D hij]
    exact core_vector (FCP.CoreRotation.rotation D i j) (fun k => coord k A) i j k f (h k)

/-- The original generators act on the factors as on a vector, a spinor and gamma matrices. -/
theorem acts : Acts (V := SmoothCore N) (g D) (coord (N := N)) (majorana D) (rotN D) (σ D) :=
  ⟨rotN_X D, rotN_θ D, fun _ _ => σ_skew D, fun _ _ => σ_gamma D, rotN_diag D⟩

/-- **The highest-weight equations of `(2(m+1),1,0,0)`** and the finite-dimensional stable space, for every `N` and every algebra datum. -/
theorem general_weight (m : ℕ) {f : SmoothCore N} (hf : ∀ i j, rotN D i j f = 0) : HW2 (rotN D) (2 * (m + 1 : ℕ)) 1 (Φ D m zv wv f) ∧
    ∃ F : Submodule ℂ (SmoothCore N), FiniteDimensional ℂ F ∧ Stable (rotN D) (fun _ => True) F ∧ Φ D m zv wv f ∈ F :=
  ⟨Acts.highest_weight (V := SmoothCore N) (acts D) hf m, Acts.orbit (V := SmoothCore N) (acts D) hf zv wv m⟩
end General

theorem rotN_two : rotN M = rot M := rfl

/-- **The mixed-type function of the original model** has the highest-weight equations of `(2(m+1),1,0,0)` for the literal generators `rot M`, and lies in a
finite-dimensional space stable under them. -/
theorem highest_weight_orbit (m : ℕ) {f : SmoothCore 2} (hf : ∀ i j, rot M i j f = 0) : HW2 (rot M) (2 * (m + 1 : ℕ)) 1 (Φ M m zv wv f) ∧
    ∃ F : Submodule ℂ (SmoothCore 2), FiniteDimensional ℂ F ∧ Stable (rot M) (fun _ => True) F ∧ Φ M m zv wv f ∈ F := by
  rw [← rotN_two] at hf ⊢; exact general_weight M m hf

#print axioms general_weight
#print axioms highest_weight_orbit

/-! ### Finite rotations of the original model. -/

/-- The matrix that acts on `z` and `w`: the literal spatial rotation of the source. -/
def Sm (i : SpaceIndex) (t : ℝ) : Matrix SpaceIndex SpaceIndex ℂ := (realSpatialPlaneRotation i t).map Complex.ofReal
def sp (i : SpaceIndex) (t : ℝ) : Matrix SpinIndex SpinIndex ℂ := (realSpinPlaneRotation M i t).map Complex.ofReal

theorem map_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ} (h : A * B = 1) : A.map Complex.ofReal * B.map Complex.ofReal = 1 := by
  have := congrArg (Complex.ofRealHom.mapMatrix (m := ι)) h
  rwa [map_mul, map_one] at this

theorem action_θ (i : SpaceIndex) (t : ℝ) (b : SpinIndex) (A : ColorIndex 2) (f : SmoothCore 2) : pairedPlaneCoreAction i t (majorana M b A f) = ∑ a, sp i t a b • majorana M a A (pairedPlaneCoreAction i t f) := by
  have h := pairedPlaneCoreAction_fermionAction i t b A f
  rw [← realSpinPlaneRotation_map] at h; exact h

theorem action_X (i : SpaceIndex) (t : ℝ) (k : SpaceIndex) (A : ColorIndex 2) (f : SmoothCore 2) : pairedPlaneCoreAction i t (coord (N := 2) k A f) = ∑ l, Sm i t l k • coord (N := 2) l A (pairedPlaneCoreAction i t f) :=
  pairedPlaneCoreAction_position i t k A f

theorem sp_gamma (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (l : SpaceIndex) : (sp i t).transpose * g M l = ∑ k, Sm i t l k • (g M k * (sp i t).transpose) := by
  have h := kinetic_gamma_contraction M i hi t l
  rw [Finset.sum_mul] at h
  exact h.trans (Finset.sum_congr rfl fun k _ => smul_mul_assoc _ _ _)

/-- **The finite rotation law** on the original smooth core: the polarization vectors turn with `S = exp t(E_i8 − E_8i)`, not with its inverse. -/
theorem plane_law (m : ℕ) (z w : SpaceIndex → ℂ) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (Φ M m z w f) = Φ M m ((Sm i t).mulVec z) ((Sm i t).mulVec w) (pairedPlaneCoreAction i t f) := by
  have h1 := action_X i t
  have h2 := action_θ i t
  -- the action is made opaque: unfolding it exhausts the kernel
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ (SmoothCore 2), ∀ f, pairedPlaneCoreAction i t f = T f := ⟨(pairedPlaneCoreAction i t).toLinearMap, fun _ => rfl⟩
  simp only [hT] at h1 h2 ⊢
  exact core_finite M T h1 h2 (map_orth (realSpatialPlaneRotation_orthogonal i t).2) (map_orth (realSpatialPlaneRotation_orthogonal i t).1) (map_orth (realSpinPlaneRotation_orthogonal M i t).1) (sp_gamma i hi t) m z w f

/-- **Equal integrated norms.** -/
theorem norm_law (m : ℕ) (z w : SpaceIndex → ℂ) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) {f : SmoothCore 2} (hf : pairedPlaneCoreAction i t f = f) :
    ‖coreToL2 (Φ M m ((Sm i t).mulVec z) ((Sm i t).mulVec w) f)‖ = ‖coreToL2 (Φ M m z w f)‖ := by
  have h := plane_law m z w i hi t f
  rw [hf] at h
  rw [← h, ← pairedPlaneL2Action_core]; exact (pairedPlaneL2Action i t).norm_map _

#print axioms plane_law
#print axioms norm_law
end
end FCP.MixedType
