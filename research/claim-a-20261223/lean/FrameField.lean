import FrameSlice

/-! LOCAL CANDIDATE, not qualified. The frozen bound for a rotation type for every direction of the valley and every colour vector.

`X` consists of highest-weight vectors for the ORIGINAL axes. The slice is `x · n = r u` with `n` the row `c` of a rotation of colours and
`u = cos s e_o + sin s q` any unit vector. The fermion term is the original massless field at the frozen configuration `r u ⊗ n`.
One slice at a time; no cells, no statement about the full Hamiltonian or its spectrum. -/
set_option autoImplicit false

namespace FCP.FrameField
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.FrozenInequality FCP.FrozenForm FCP.FrozenSource FCP.SliceBound FCP.SliceTypeBound FCP.SliceField
open FCP.GeneratorRelations FCP.RotationAlgebra FCP.FrameChange FCP.FrameWeights FCP.FrameSlice
open FCP.CoreRotation (coord momentum majorana core_relations)

variable {S : Matrix (Fin 9) (Fin 9) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}

/-- A rotation of colours commutes with the cross product. -/
theorem eps_rotate (hR : R * R.transpose = 1) (hd : R.det = 1) (c a b : Fin 3) :
    ∑ A, ∑ B, eps (Pi.single c 1) A B * ((R A a : ℝ) : ℂ) * ((R B b : ℝ) : ℂ) = eps (R c) a b := by
  have h : R.adjugate = R.transpose := by
    calc R.adjugate = R.adjugate * (R * R.transpose) := by rw [hR, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]
  rw [Matrix.adjugate_fin_three] at h
  have e : ∀ i j, ((!![R 1 1 * R 2 2 - R 1 2 * R 2 1, -(R 0 1 * R 2 2) + R 0 2 * R 2 1, R 0 1 * R 1 2 - R 0 2 * R 1 1;
      -(R 1 0 * R 2 2) + R 1 2 * R 2 0, R 0 0 * R 2 2 - R 0 2 * R 2 0, -(R 0 0 * R 1 2) + R 0 2 * R 1 0;
      R 1 0 * R 2 1 - R 1 1 * R 2 0, -(R 0 0 * R 2 1) + R 0 1 * R 2 0, R 0 0 * R 1 1 - R 0 1 * R 1 0] i j : ℝ) : ℂ) = ((R j i : ℝ) : ℂ) :=
    fun i j => congrArg _ (congrFun (congrFun h i) j)
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  clear e
  simp at e00 e01 e02 e10 e11 e12 e20 e21 e22
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [eps, Fin.sum_univ_three] <;>
  first
  | ring1
  | linear_combination e00 | linear_combination e01 | linear_combination e02
  | linear_combination e10 | linear_combination e11 | linear_combination e12
  | linear_combination e20 | linear_combination e21 | linear_combination e22
  | linear_combination -e00 | linear_combination -e01 | linear_combination -e02
  | linear_combination -e10 | linear_combination -e11 | linear_combination -e12
  | linear_combination -e20 | linear_combination -e21 | linear_combination -e22

/-- `r u ⊗ n`. -/
def valley (r : ℝ) (u : Fin 9 → ℝ) (n : Fin 3 → ℝ) : Boson 2 := WithLp.toLp 2 fun p => r * u p.1 * n p.2

theorem field_valley (M : AlgebraData 2) (hM : ∀ A B C, M.structureConstant A B C = Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C)
    (r : ℝ) (u : Fin 9 → ℝ) (n : Fin 3 → ℝ) (z : Fermion 2) : M.deformedFermionField 1 0 (valley r u n) z =
      ((1 / 2 * (Real.sqrt 2 * r) : ℝ) : ℂ) • ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2,
        (Complex.I * (((∑ j, u j • M.gamma j) p.1 q.1 : ℝ) : ℂ) * eps n p.2 q.2) • M.theta p.1 p.2 (M.theta q.1 q.2 z) := by
  have hc : ∀ p q : FrequencyIndex 2, (∑ j : SpaceIndex, ∑ C : ColorIndex 2,
      M.structureConstant q.2 p.2 C * valley r u n (j, C) * M.gamma j p.1 q.1) =
      Real.sqrt 2 * r * (∑ c, FCP.BFSSSU2.epsilon3 q.2 p.2 c * n c) * (∑ j, u j • M.gamma j) p.1 q.1 := fun p q => by
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hM, Matrix.smul_apply, smul_eq_mul]
    change _ * (r * u j * n C) * _ = _
    ring
  have hf := congrArg (fun T : Fermion 2 →L[ℝ] Fermion 2 => T z) (M.deformedFermionField_bracket (valley r u n))
  rw [← M.frequency_bracket_contraction] at hf
  have ev : ∀ (c : ℂ) (K : FrequencyIndex 2 → FrequencyIndex 2 → ℂ) (T : FrequencyIndex 2 → FrequencyIndex 2 → (Fermion 2 →L[ℂ] Fermion 2)),
      ((c • ∑ p, ∑ q, K p q • T p q).restrictScalars ℝ) z = ∑ p, ∑ q, (c * K p q) • T p q z := fun c K T => by
    change (c • ∑ p, ∑ q, K p q • T p q) z = _
    simp only [_root_.smul_apply, _root_.sum_apply, Finset.smul_sum, smul_smul]
  refine hf.trans ((ev _ _ _).trans ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc p q, smul_smul]
  refine congrArg (· • M.theta p.1 p.2 (M.theta q.1 q.2 z)) ?_
  rw [eps_eq]
  push_cast
  ring

/-- The frozen fermion term of the frame is the original field at `r S_o ⊗ R_c`. -/
theorem frame_field (M : AlgebraData 2) (hM : ∀ A B C, M.structureConstant A B C = Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C)
    (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (hd : R.det = 1) (o : Fin 9) (r : ℝ) (c : Fin 3) (z : Fermion 2) :
    M.deformedFermionField 1 0 (valley r (S o) (R c)) z = ((1 / 2 * (Real.sqrt 2 * r) : ℝ) : ℂ) •
      ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2, beta (fdata M hS) o (Pi.single c 1) p q •
        ((∑ b, ((R p.2 b : ℝ) : ℂ) • M.theta p.1 b) ((∑ b, ((R q.2 b : ℝ) : ℂ) • M.theta q.1 b) z)) := by
  rw [field_valley M hM]
  congr 1
  have eb : ∀ (β β' : SpinIndex) (A B : Fin 3), beta (fdata M hS) o (Pi.single c 1) (β, A) (β', B) =
      Complex.I * (((∑ j, S o j • M.gamma j) β β' : ℝ) : ℂ) * eps (Pi.single c 1) A B := fun _ _ _ _ => rfl
  simp only [Fintype.sum_prod_type, eb]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
  refine Finset.sum_congr rfl fun β' _ => ?_
  generalize Complex.I * (((∑ j, S o j • M.gamma j) β β' : ℝ) : ℂ) = K
  have e : ∀ A B, (K * eps (Pi.single c 1) A B) • ((∑ b, ((R A b : ℝ) : ℂ) • M.theta β b) ((∑ b, ((R B b : ℝ) : ℂ) • M.theta β' b) z)) =
      ∑ a, ∑ b, (K * (eps (Pi.single c 1) A B * ((R A a : ℝ) : ℂ) * ((R B b : ℝ) : ℂ))) • M.theta β a (M.theta β' b z) := fun A B => by
    simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by congr 1; ring
  simp only [e, ← eps_rotate hR hd c, Finset.mul_sum, Finset.sum_smul]
  -- reorder `Σ_a Σ_b Σ_A Σ_B`
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  rfl

/-- `Σ A_pq t_p t_q`. -/
def quadOp {D ι : Type*} [Fintype ι] [AddCommGroup D] [Module ℂ D] (t : ι → D →ₗ[ℂ] D) (A : Matrix ι ι ℂ) : D →ₗ[ℂ] D :=
  ∑ p, ∑ q, A p q • (t p).comp (t q)

theorem quadOp_apply {D ι V : Type*} [Fintype ι] [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V] (t : ι → D →ₗ[ℂ] D)
    (A : Matrix ι ι ℂ) (ev : D →ₗ[ℂ] V) (f : D) : ev (quadOp t A f) = ∑ p, ∑ q, A p q • ev (t p (t q f)) := by
  simp only [quadOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]

theorem quad_operator {D E ι : Type*} [Fintype ι] [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : D →ₗ[ℂ] E)
    (t : ι → D →ₗ[ℂ] D) (ht : ∀ p, Sym e (t p)) (A : Matrix ι ι ℂ) (f : D) : quad e t f A = inner ℂ (e f) (e (quadOp t A f)) := by
  change ∑ p, ∑ q, A p q * inner ℂ (e (t p f)) (e (t q f)) = _
  rw [quadOp_apply]
  simp only [inner_sum, inner_smul_right, ht _ f _]

/-! Instances fixed once, with free operators. -/

theorem core_quad (e : SmoothCore 2 →ₗ[ℂ] Lp (Fermion 2) 2 (volume : Measure Y)) (t : SpinIndex × Fin 3 → SmoothCore 2 →ₗ[ℂ] SmoothCore 2)
    (ht : ∀ p, Sym e (t p)) (A : Matrix (SpinIndex × Fin 3) (SpinIndex × Fin 3) ℂ) (f : SmoothCore 2) :
    quad e t f A = inner ℂ (e f) (e (quadOp t A f)) := quad_operator e t ht A f

theorem core_value (t : SpinIndex × Fin 3 → SmoothCore 2 →ₗ[ℂ] SmoothCore 2) (T : SpinIndex × Fin 3 → Fermion 2 →L[ℂ] Fermion 2)
    (A : Matrix (SpinIndex × Fin 3) (SpinIndex × Fin 3) ℂ) (x : Boson 2) (h : ∀ p f, t p f x = T p (f x)) (f : SmoothCore 2) :
    quadOp t A f x = ∑ p, ∑ q, A p q • T p (T q (f x)) := by
  refine (quadOp_apply t A (evalAt x) f).trans ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg _ ?_
  exact (h p _).trans (congrArg _ (h q f))

theorem rot_rotations (M : AlgebraData 2) : Rotations (rot M) :=
  gen_rotations (D := SmoothCore 2) M (coord (N := 2)) (momentum (N := 2)) (majorana M) (core_relations M)

section Energy
variable (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (o : Fin 9) (r : ℝ) (c : Fin 3)

/-- The points of the slice `x · R_c = r S_o`. -/
def point (y : Y) : Boson 2 := frame hS hR (emb o r c y)

theorem fslice_norm_sq (f : SmoothCore 2) : ‖fslice hS hR o r c f‖ ^ 2 = ∫ y, ‖f (point hS hR o r c y)‖ ^ 2 :=
  slice_norm_sq o r c (pull hS hR f)

theorem fslice_inner (f g : SmoothCore 2) : inner ℂ (fslice hS hR o r c f) (fslice hS hR o r c g) =
    ∫ y, inner ℂ (f (point hS hR o r c y)) (g (point hS hR o r c y)) := slice_inner o r c (pull hS hR f) (pull hS hR g)

/-- The Majoranas of the frame as linear maps, indexed by pairs. -/
def fpair (M : AlgebraData 2) (R : Matrix (Fin 3) (Fin 3) ℝ) (s : SpinIndex × Fin 3) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 := fmaj M R s.1 s.2

theorem fmaj_value (M : AlgebraData 2) (β : SpinIndex) (a : Fin 3) (f : SmoothCore 2) (x : Boson 2) :
    fmaj M R β a f x = (∑ b, ((R a b : ℝ) : ℂ) • M.theta β b) (f x) := by
  change evalAt x (fmaj M R β a f) = _
  simp only [fmaj, majR, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
  rfl

theorem quadOp_value (M : AlgebraData 2) (f : SmoothCore 2) (x : Boson 2) :
    quadOp (fpair M R) (beta (fdata M hS) o (Pi.single c 1)) f x = ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2, beta (fdata M hS) o (Pi.single c 1) p q •
        ((∑ b, ((R p.2 b : ℝ) : ℂ) • M.theta p.1 b) ((∑ b, ((R q.2 b : ℝ) : ℂ) • M.theta q.1 b) (f x))) := by
  have h : ∀ p g, fpair M R p g x = (∑ b, ((R p.2 b : ℝ) : ℂ) • M.theta p.1 b) (g x) := fun p g => fmaj_value M p.1 p.2 g x
  generalize beta (fdata M hS) o (Pi.single c 1) = A
  generalize fpair M R = t at h ⊢
  exact core_value t (fun p => ∑ b, ((R p.2 b : ℝ) : ℂ) • M.theta p.1 b) A x h f

theorem fsym_pair (M : AlgebraData 2) : ∀ s : SpinIndex × Fin 3, Sym (fslice hS hR o r c) (fpair M R s) :=
  fun s => fsym_maj hS hR o r c M s.1 s.2

theorem frame_quad_operator (M : AlgebraData 2) (f : SmoothCore 2) :
    quad (fslice hS hR o r c) (fpair M R) f (beta (fdata M hS) o (Pi.single c 1)) =
      inner ℂ (fslice hS hR o r c f) (fslice hS hR o r c (quadOp (fpair M R) (beta (fdata M hS) o (Pi.single c 1)) f)) :=
  by
    have h := fsym_pair hS hR o r c M
    generalize beta (fdata M hS) o (Pi.single c 1) = A
    generalize fslice hS hR o r c = e at h ⊢
    generalize fpair M R = t at h ⊢
    exact core_quad e t h A f

theorem frame_quad (M : AlgebraData 2) (hM : ∀ A B C, M.structureConstant A B C = Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C) (hd : R.det = 1)
    (f : SmoothCore 2) : ((1 / 2 * (Real.sqrt 2 * r) : ℝ) : ℂ) *
        quad (fslice hS hR o r c) (fun s : SpinIndex × Fin 3 => fmaj M R s.1 s.2) f (beta (fdata M hS) o (Pi.single c 1)) =
      ∫ y, inner ℂ (f (point hS hR o r c y)) (M.deformedFermionField 1 0 (valley r (S o) (R c)) (f (point hS hR o r c y))) := by
  have e : ∀ x, ((1 / 2 * (Real.sqrt 2 * r) : ℝ) : ℂ) • quadOp (fpair M R) (beta (fdata M hS) o (Pi.single c 1)) f x =
      M.deformedFermionField 1 0 (valley r (S o) (R c)) (f x) := fun x => by
    rw [quadOp_value, frame_field M hM hS hR hd]
  have e2 : quad (fslice hS hR o r c) (fun s : SpinIndex × Fin 3 => fmaj M R s.1 s.2) f (beta (fdata M hS) o (Pi.single c 1)) =
      inner ℂ (fslice hS hR o r c f) (fslice hS hR o r c (quadOp (fpair M R) (beta (fdata M hS) o (Pi.single c 1)) f)) := frame_quad_operator hS hR o r c M f
  rw [e2, fslice_inner, ← integral_const_mul]
  simp only [← e, inner_smul_right]

/-- Frozen energy on the slice `x · R_c = r S_o`: transverse kinetic energy and oscillator in the frame `(S, R)`, and the original fermion
field at `r S_o ⊗ R_c`. -/
def frameEnergy (M : AlgebraData 2) (f : SmoothCore 2) : ℝ :=
  1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, ((∫ y, ‖fmom S R k (c.succAbove m) f (point hS hR o r c y)‖ ^ 2) +
    2 * r ^ 2 * ∫ y, ‖fcoord S R k (c.succAbove m) f (point hS hR o r c y)‖ ^ 2)) +
  (∫ y, inner ℂ (f (point hS hR o r c y)) (M.deformedFermionField 1 0 (valley r (S o) (R c)) (f (point hS hR o r c y)))).re
end Energy

attribute [local irreducible] coord momentum majorana slice quad beta rot fslice fcoord fmom fmaj valley point in
set_option maxHeartbeats 1600000 in
/-- **The frozen bound for a rotation type, every direction and every colour vector.** `X`: highest-weight vectors for the original axes. -/
theorem direction_bound (o : Fin 9) (r : ℝ) (c : Fin 3) (hr : 0 ≤ r) (q : Fin 9 → ℝ) (hq : q o = 0) (hq1 : ∑ b, q b * q b = 1) (s : ℝ)
    (hR : R * R.transpose = 1) (hd : R.det = 1) {i : Fin 9} (hi : i ≠ o) {X : Set (SmoothCore 2)}
    (hc : ∀ v ∈ X, ∃ w : ℂ, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o i v = w • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ i → rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData o a v =
      (-Complex.I) • rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData i a v)
    (hW : FiniteDimensional ℂ (generated (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) X))
    {a b a' b' : Fin 9} (h : Axes o a b a' b') {N : ℝ}
    (hN : ∀ v ∈ X, rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a b v + rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData a' b' v = (N : ℂ) • v)
    (f : SmoothCore 2) (hf : f ∈ generated (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) X) :
    Real.sqrt 2 * r * (N - 2) * (∫ y, ‖f (point (turnS_orthogonal o q hq hq1 s) hR o r c y)‖ ^ 2) ≤
      frameEnergy (turnS_orthogonal o q hq hq1 s) hR o r c FCP.BFSSSU2GaugeG1A.pairedAlgebraData f := by
  have hJ := rot_rotations FCP.BFSSSU2GaugeG1A.pairedAlgebraData
  obtain ⟨X', eW, hc', hr', hN'⟩ := turned_weights (D := SmoothCore 2) (J := rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) hJ q hq hq1 s hc hraise hN hW
  have k := frame_bound (turnS_orthogonal o q hq hq1 s) hR o r c FCP.BFSSSU2GaugeG1A.pairedAlgebraData hr hi hc' hr' (by rw [eW]; exact hW) h hN' f
    (by rw [eW]; exact hf)
  have hq' := congrArg Complex.re (frame_quad (turnS_orthogonal o q hq hq1 s) hR o r c FCP.BFSSSU2GaugeG1A.pairedAlgebraData paired_structureConstant hd f)
  rw [Complex.re_ofReal_mul] at hq'
  have h2 : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [hq', h2, fslice_norm_sq] at k
  unfold frameEnergy
  simp only [← fslice_norm_sq] at k ⊢
  exact k

#print axioms eps_rotate
#print axioms field_valley
#print axioms frame_field
#print axioms frame_quad
#print axioms direction_bound
end
end FCP.FrameField
