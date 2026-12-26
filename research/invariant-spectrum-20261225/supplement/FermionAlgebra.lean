import QuarterTurn
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
/-! SUPPLEMENT to the review of the invariant spectrum; not part of the candidate, not qualified. The generators of rotations on spinors and on the fermion space satisfy the relations of so(9), with the signs of the spatial generators and without a constant. -/
set_option autoImplicit false
namespace FCP.FermionAlgebra
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.QuarterTurn FCP.BFSSP3AuxHardyG18G FCP.BFSSS1V0 FCP.BFSSSource48NormalizedFockGamma FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector FCP.BFSSP3M4LB1C1OriginalSource48SkewKMajoranaCovariance
local notation "M" => pairedAlgebraData
/-- The spin generator of the plane `(i, j)`, on the 48 fermion labels: the same on each colour. -/
def spinMatrix (i j : SpaceIndex) : Matrix Source48Label Source48Label ℝ :=
  Matrix.of fun p q => if (pairedLabelEquiv.symm p).2 = (pairedLabelEquiv.symm q).2 then (M).sourceSpinPlaneGenerator i j (pairedLabelEquiv.symm p).1 (pairedLabelEquiv.symm q).1 else 0

/-- The fermion generator of the plane `(i, j)`. -/
def K (i j : SpaceIndex) : Op := originalSource48BivectorK (spinMatrix i j)

theorem K_eight (i : SpaceIndex) : K i 8 = planeK M i := rfl

theorem S_eq {i j : SpaceIndex} (h : i ≠ j) : (M).sourceSpinPlaneGenerator i j = (1 / 2 : ℝ) • ((M).gamma i * (M).gamma j) := by
  unfold AlgebraData.sourceSpinPlaneGenerator
  rw [(M).sourceGammaTwo_eq_mul i j h]

/-- Two planes with one common axis `k`, spin part. -/
theorem spin_bracket {i j k : SpaceIndex} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    (M).sourceSpinPlaneGenerator j k * (M).sourceSpinPlaneGenerator i k - (M).sourceSpinPlaneGenerator i k * (M).sourceSpinPlaneGenerator j k = (M).sourceSpinPlaneGenerator i j ∧
    (M).sourceSpinPlaneGenerator j k * (M).sourceSpinPlaneGenerator i j - (M).sourceSpinPlaneGenerator i j * (M).sourceSpinPlaneGenerator j k = -(M).sourceSpinPlaneGenerator i k := by
  rw [S_eq hi, S_eq hj, S_eq hij]
  exact S_bracket (M).gamma (fun i => OAI.BFSSGamma.gamma_sq (M).gamma (M).gamma_clifford i) (fun i j h => OAI.BFSSGamma.gamma_anti (M).gamma (M).gamma_clifford h) hij hi hj

/-- `A ↦ A ⊗ 1` on the 48 labels. -/
def lift (A : GammaMatrix) : Matrix Source48Label Source48Label ℝ :=
  Matrix.of fun p q => if (pairedLabelEquiv.symm p).2 = (pairedLabelEquiv.symm q).2 then A (pairedLabelEquiv.symm p).1 (pairedLabelEquiv.symm q).1 else 0

theorem lift_mul (A B : GammaMatrix) : lift (A * B) = lift A * lift B := by
  ext p q
  rw [Matrix.mul_apply, ← pairedLabelEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [lift, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mul_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : (pairedLabelEquiv.symm p).2 = (pairedLabelEquiv.symm q).2
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (pairedLabelEquiv.symm q).2 (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [h]
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases h1 : c = (pairedLabelEquiv.symm q).2
    · subst h1; simp [h]
    · simp [h1]

theorem lift_sub (A B : GammaMatrix) : lift (A - B) = lift A - lift B := by
  ext p q; simp only [lift, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem lift_neg (A : GammaMatrix) : lift (-A) = -lift A := by
  ext p q; simp only [lift, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp

theorem spinMatrix_skew (i j : SpaceIndex) (p q : Source48Label) : spinMatrix i j p q = -spinMatrix i j q p := by
  have h : ∀ a b, (M).sourceSpinPlaneGenerator i j a b = -(M).sourceSpinPlaneGenerator i j b a := fun a b =>
    congrArg (fun A : GammaMatrix => A b a) ((M).sourceSpinPlaneGenerator_skew i j)
  simp only [spinMatrix, Matrix.of_apply]
  by_cases hc : (pairedLabelEquiv.symm p).2 = (pairedLabelEquiv.symm q).2
  · rw [ite_eq_left hc, ite_eq_left hc.symm, h]
  · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc), neg_zero]

/-! The operations of the fermion operators are passed on explicitly. Otherwise Lean compares two ways to name them by unfolding a space of dimension `2^24`. -/
theorem scalars (a : ℝ) (x : Op) : a • x = (a : ℂ) • x := FCP.BFSSS1V52L9E5B0.originalFockOperator_real_smul_eq_complex_smul a x
theorem op_mul : (inferInstance : Mul Op) = NonUnitalNonAssocSemiring.toMul := rfl
theorem op_sub : (inferInstance : Sub Op) = SubNegMonoid.toSub := rfl
theorem op_neg : (inferInstance : Neg Op) = SubNegMonoid.toNeg := rfl
theorem op_add : (inferInstance : AddCommMonoid Op) = NonUnitalNonAssocSemiring.toAddCommMonoid := rfl

/-- The project's quadratic, unfolded once. -/
theorem K_quad (A : Matrix Source48Label Source48Label ℝ) : originalSource48BivectorK A = quadN (inferInstance : Mul Op) (inferInstance : AddCommMonoid Op) sourceNormalizedGamma A := by
  unfold originalSource48BivectorK quadN
  with_reducible rfl

/-- **Fermion generators close without a constant.** -/
theorem K_bracket (A B : Matrix Source48Label Source48Label ℝ) (hA : ∀ p q, A p q = -A q p) :
    originalSource48BivectorK A * originalSource48BivectorK B - originalSource48BivectorK B * originalSource48BivectorK A = originalSource48BivectorK (A * B - B * A) := by
  have h := commutator_native (R := Op) _ _ _ op_mul op_sub op_add scalars sourceNormalizedGamma (originalSource48BivectorK A) A B hA
    (originalSource48BivectorK_skew_commutator_gamma A hA)
  rw [K_quad B, K_quad (A * B - B * A)]
  exact h

theorem K_neg (A : Matrix Source48Label Source48Label ℝ) : originalSource48BivectorK (-A) = -originalSource48BivectorK A := by
  have h := neg_native (R := Op) _ _ _ op_mul op_neg op_add scalars sourceNormalizedGamma A
  rw [K_quad (-A), K_quad A]
  exact h

theorem spinMatrix_lift (i j : SpaceIndex) : spinMatrix i j = lift ((M).sourceSpinPlaneGenerator i j) := rfl

theorem spinMatrix_bracket {i j k : SpaceIndex} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    spinMatrix j k * spinMatrix i k - spinMatrix i k * spinMatrix j k = spinMatrix i j ∧ spinMatrix j k * spinMatrix i j - spinMatrix i j * spinMatrix j k = -spinMatrix i k := by
  constructor
  · rw [spinMatrix_lift, spinMatrix_lift, spinMatrix_lift, ← lift_mul, ← lift_mul, ← lift_sub, (spin_bracket hij hi hj).1]
  · rw [spinMatrix_lift, spinMatrix_lift, spinMatrix_lift, ← lift_mul, ← lift_mul, ← lift_sub, (spin_bracket hij hi hj).2, lift_neg]

theorem K_def (i j : SpaceIndex) : K i j = originalSource48BivectorK (spinMatrix i j) := rfl

/-- **Two planes with one common axis `k`**, fermion part: the relations of the spatial generators, no constant. -/
theorem fermion_bracket {i j k : SpaceIndex} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) : K j k * K i k - K i k * K j k = K i j := by
  rw [K_def, K_def, K_def, K_bracket _ _ (spinMatrix_skew j k), (spinMatrix_bracket hij hi hj).1]

theorem fermion_bracket' {i j k : SpaceIndex} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) : K j k * K i j - K i j * K j k = -K i k := by
  rw [K_def, K_def, K_def, K_bracket _ _ (spinMatrix_skew j k), (spinMatrix_bracket hij hi hj).2, K_neg]

theorem spin_disjoint {i j k l : SpaceIndex} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (M).sourceSpinPlaneGenerator i j * (M).sourceSpinPlaneGenerator k l - (M).sourceSpinPlaneGenerator k l * (M).sourceSpinPlaneGenerator i j = 0 := by
  rw [S_eq hij, S_eq hkl]
  exact S_disjoint (M).gamma (fun i j h => OAI.BFSSGamma.gamma_anti (M).gamma (M).gamma_clifford h) hik hil hjk hjl

/-- **Planes without a common axis commute**, fermion part. With the brackets above these are all relations of so(9). -/
theorem fermion_disjoint {i j k l : SpaceIndex} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) : K i j * K k l - K k l * K i j = 0 := by
  have m : spinMatrix i j * spinMatrix k l - spinMatrix k l * spinMatrix i j = 0 := by
    rw [spinMatrix_lift, spinMatrix_lift, ← lift_mul, ← lift_mul, ← lift_sub, spin_disjoint hij hkl hik hil hjk hjl]
    ext p q; simp [lift]
  rw [K_def, K_def, K_bracket _ _ (spinMatrix_skew i j), m, originalSource48BivectorK_zero]

theorem K_flip (i j : SpaceIndex) : K i j = -K j i := by
  have h : spinMatrix i j = -spinMatrix j i := by
    have : (M).sourceSpinPlaneGenerator i j = -(M).sourceSpinPlaneGenerator j i := by unfold AlgebraData.sourceSpinPlaneGenerator AlgebraData.gammaTwo; module
    rw [spinMatrix_lift, spinMatrix_lift, this, lift_neg]
  rw [K_def, K_def, h, K_neg]

section Abstract
variable {H : Type*} [NormedAddCommGroup H]
theorem quarter_complex [NormedSpace ℂ H] [CompleteSpace H] {X Y Z : H →L[ℂ] H} (h1 : X * Y - Y * X = Z) (h2 : X * Z - Z * X = -Y) (s : ℝ) :
    NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • X) * NormedSpace.exp ((s : ℂ) • Y) = NormedSpace.exp ((s : ℂ) • Z) * NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • X) := by
  let : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℝ ℂ _
  exact quarter h1 h2 s
theorem exp_sign [NormedSpace ℂ H] {X Y : H →L[ℂ] H} (h : Y = -X) (t : ℝ) : NormedSpace.exp (((-t : ℝ) : ℂ) • X) = NormedSpace.exp ((t : ℂ) • Y) := by
  rw [h, Complex.ofReal_neg, neg_smul, smul_neg]
theorem conj_unitary [InnerProductSpace ℂ H] [CompleteSpace H] (u v : unitary (H →L[ℂ] H)) (z : H →L[ℂ] H) (h : (u : H →L[ℂ] H) * v = z * u) :
    ((u * v * u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = z := by
  change (u : H →L[ℂ] H) * v * star (u : H →L[ℂ] H) = z
  rw [h, mul_assoc, Unitary.mul_star_self_of_mem u.2, mul_one]
end Abstract
theorem quarter_op (X Y Z : Op) (h1 : X * Y - Y * X = Z) (h2 : X * Z - Z * X = -Y) (s : ℝ) :
    NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • X) * NormedSpace.exp ((s : ℂ) • Y) = NormedSpace.exp ((s : ℂ) • Z) * NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • X) := by
  have : CompleteSpace (Fermion 2) := PiLp.completeSpace 2 (fun _ : Fin (2 ^ (8 * colorDim 2)) => ℂ)
  exact quarter_complex (H := Fermion 2) h1 h2 s
theorem sign_op (X Y : Op) (h : Y = -X) (t : ℝ) : NormedSpace.exp (((-t : ℝ) : ℂ) • X) = NormedSpace.exp ((t : ℂ) • Y) := exp_sign (H := Fermion 2) h t
theorem conj_op (u v : unitary Op) (z : Op) (h : (u : Op) * v = z * u) : ((u * v * u⁻¹ : unitary Op) : Op) = z := by
  have : CompleteSpace (Fermion 2) := PiLp.completeSpace 2 (fun _ : Fin (2 ^ (8 * colorDim 2)) => ℂ)
  exact conj_unitary (H := Fermion 2) u v z h

theorem fermion_quarter {i j : SpaceIndex} (hij : i ≠ j) (hi : i ≠ 8) (hj : j ≠ 8) (t : ℝ) :
    NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • K j 8) * NormedSpace.exp ((t : ℂ) • K i 8) = NormedSpace.exp ((t : ℂ) • K i j) * NormedSpace.exp (((Real.pi / 2 : ℝ) : ℂ) • K j 8) :=
  quarter_op (K j 8) (K i 8) (K i j) (fermion_bracket hij hi hj) (fermion_bracket' hij hi hj) t

theorem unitary_def (A : AlgebraData 2) (i : SpaceIndex) (t : ℝ) : (planeUnitary A i t : Op) = NormedSpace.exp ((t : ℂ) • planeK A i) := rfl

theorem unitary_eq (i : SpaceIndex) (t : ℝ) : (planeUnitary M i t : Op) = NormedSpace.exp ((t : ℂ) • K i 8) := by
  rw [K_eight]; exact unitary_def _ i t

/-- **Conjugating the plane `(i, 8)` by a quarter turn in `(j, 8)` gives the plane `(i, j)`**, in the fermion space. -/
theorem fermion_turn {i j : SpaceIndex} (hij : i ≠ j) (hi : i ≠ 8) (hj : j ≠ 8) (t : ℝ) :
    ((planeUnitary M j (Real.pi / 2) * planeUnitary M i t * (planeUnitary M j (Real.pi / 2))⁻¹ : unitary Op) : Op) = NormedSpace.exp ((t : ℂ) • K i j) := by
  apply conj_op
  rw [unitary_eq, unitary_eq]
  exact fermion_quarter hij hi hj t

theorem fermion_sign (j : SpaceIndex) (t : ℝ) : NormedSpace.exp (((-t : ℝ) : ℂ) • K j 8) = NormedSpace.exp ((t : ℂ) • K 8 j) :=
  sign_op (K j 8) (K 8 j) (K_flip 8 j) t

#print axioms K_bracket
#print axioms spin_bracket
#print axioms spin_disjoint
#print axioms fermion_bracket
#print axioms fermion_bracket'
#print axioms fermion_disjoint
#print axioms K_flip
#print axioms fermion_turn
#print axioms fermion_sign
end
end FCP.FermionAlgebra
