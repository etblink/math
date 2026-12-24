import ClaimA
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SpectralCoreLinearMomentCompactness

/-! LOCAL CANDIDATE, not qualified. Compactness of low-energy states with `λ₂ + λ₃ ≥ 3`, for all such rotation types together.

`Heavy f`: the core function `f` lies in a space `W` as in `claim_a`, for some axes and some `N ≥ 3`. The set of heavy `f` with `q(f) ≤ E` and `‖f‖ ≤ B` is
totally bounded in `L²`. Hence it contains no infinite orthonormal sequence. The bound on the gradient comes from `V ≥ 0` and the linear growth of the
fermion field. The statement is about the smooth core, not about a closed operator; nothing is said about types with `λ₂ + λ₃ ≤ 2`, about the size of
energies, or about eigenvectors. -/
set_option autoImplicit false

namespace FCP.LowEnergy
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.ClaimA FCP.ValleyForm FCP.ValleyBound FCP.CellBound FCP.ClassBound
open scoped NNReal

/-- `f` lies in a finite-dimensional stable space all of whose constituents have `N ≥ 3`. -/
def Heavy (f : SmoothCore 2) : Prop := ∃ (o i a b a' b' : Fin 9) (N : ℝ) (W : Submodule ℂ (SmoothCore 2)), [o, i, a, b, a', b'].Nodup ∧ 3 ≤ N ∧
  FiniteDimensional ℂ W ∧ (∀ j k, j ≠ k → ∀ f ∈ W, J j k f ∈ W) ∧
  (∀ U ≤ W, (∀ j k, j ≠ k → ∀ f ∈ U, J j k f ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ (∃ w : ℂ, J o i v = w • v) ∧
    (∀ k, k ≠ o → k ≠ i → J o k v = (-Complex.I) • J i k v) ∧ J a b v + J a' b' v = (N : ℂ) • v) ∧ f ∈ W

/-- Kinetic energy is controlled by the form and the linear moment. -/
theorem kin_le (f : SmoothCore 2) : 1 / 2 * (∫ x, kin f x) ≤ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f + K * ∫ x, ‖x‖ * ‖f x‖ ^ 2 := by
  have nd := nice_volume (nice_density (0 : Fin 3 → ℝ) f)
  have ne : Integrable (fun x => fieldFull f x - fieldAlong (0 : Fin 3 → ℝ) f x) := (nice_volume (nice_fieldFull f)).sub (nice_volume (nice_fieldAlong _ f))
  have ns : Integrable (fun x => density (0 : Fin 3 → ℝ) f x + (fieldFull f x - fieldAlong (0 : Fin 3 → ℝ) f x)) := nd.add ne
  have i1 := (nice_volume (nice_kin f)).const_mul (1 / 2)
  have i2 := (nice_volume (nice_weight f)).const_mul K
  rw [coreForm_density 0 f, ← integral_add nd ne, ← integral_const_mul, ← integral_const_mul, ← integral_add ns i2]
  refine integral_mono i1 (ns.add i2) fun x => ?_
  change 1 / 2 * kin f x ≤ 1 / 2 * kin f x + V x * ‖f x‖ ^ 2 + fieldAlong 0 f x + (fieldFull f x - fieldAlong 0 f x) + K * (‖x‖ * ‖f x‖ ^ 2)
  have h2 : -(K * ‖x‖) * ‖f x‖ ^ 2 ≤ fieldFull f x := by
    have h3 := FCP.BFSSSU2GaugeG1A.pairedAlgebraData.deformedFermionField_inner_lower 1 0 x (f x)
    rw [abs_one, abs_zero, one_mul, add_zero] at h3
    rw [fieldFull_eq]; exact h3
  have h4 := mul_nonneg (FCP.ColourNet.V_nonneg x) (sq_nonneg ‖f x‖)
  linarith

theorem gradient_sq (f : SmoothCore 2) :
    ‖OAI.BFSSSliceSobolev.gradient (volume : Measure (Boson 2)) (EuclideanSpace.basisFun (SpaceIndex × ColorIndex 2) ℝ) f‖ ^ 2 = ∫ x, kin f x := by
  rw [OAI.BFSSSliceSobolev.gradient_norm_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine Eq.trans ?_ (kin_eq f x).symm
  exact Finset.sum_congr rfl fun p _ => by rw [EuclideanSpace.basisFun_apply]; rfl

/-- **Low-energy heavy states form a totally bounded set**, all types with `λ₂ + λ₃ ≥ 3` together. -/
theorem heavy_totallyBounded (E B : ℝ) :
    TotallyBounded (coreToL2 '' {f : SmoothCore 2 | Heavy f ∧ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f ≤ E ∧ ∫ x, ‖f x‖ ^ 2 ≤ B ^ 2}) := by
  obtain ⟨c, C, hc, hC, h⟩ := claim_a
  let S := {f : SmoothCore 2 | Heavy f ∧ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f ≤ E ∧ ∫ x, ‖f x‖ ^ 2 ≤ B ^ 2}
  have hm : ∀ f : S, ∫ x, ‖x‖ * ‖(f : SmoothCore 2) x‖ ^ 2 ≤ |E + C * B ^ 2| / c := fun f => by
    obtain ⟨o, i, a, b, a', b', N, W, h1, h2, h3, h4, h5, h6⟩ := f.2.1
    have h7 := h o i a b a' b' N W h1 h2 h3 h4 h5 f h6
    have h8 := mul_le_mul_of_nonneg_left f.2.2.2 hC
    rw [le_div_iff₀ hc, mul_comm]
    linarith [le_abs_self (E + C * B ^ 2), f.2.2.1]
  set D := |E + C * B ^ 2| / c with hD
  have hD0 : 0 ≤ D := by positivity
  have hK := K_nonneg
  have ht := OAI.BFSSSliceSobolev.core_linear_moment_totallyBounded (F := Fermion 2) (fun f : S => (f : SmoothCore 2))
    (Real.toNNReal (√(2 * (|E| + K * D)))) (Real.toNNReal |B|) (Real.toNNReal D) (fun f => ?_) (fun f => ?_)
    (fun f => (hm f).trans (Real.le_coe_toNNReal D))
  · have e : Set.range (fun f : S => OAI.BFSSSliceSobolev.toL2 (volume : Measure (Boson 2)) (f : SmoothCore 2)) = coreToL2 '' S := by
      ext u
      exact ⟨fun ⟨f, hf⟩ => ⟨f, f.2, hf⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩
    rw [e] at ht; exact ht
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) (Real.le_coe_toNNReal _)
    rw [gradient_sq]
    have h1 := kin_le f
    have h2 := mul_le_mul_of_nonneg_left (hm f) hK
    linarith [f.2.2.1, le_abs_self E]
  · refine le_trans ((sq_le_sq₀ (norm_nonneg _) (abs_nonneg B)).mp ?_) (Real.le_coe_toNNReal _)
    rw [OAI.BFSSSliceSobolev.toL2_norm_sq, sq_abs]; exact f.2.2.2

/-- **Only finitely many orthogonal heavy states below any energy**, whatever their rotation types. -/
theorem no_orthonormal_sequence (E : ℝ) (u : ℕ → SmoothCore 2) (hu : ∀ n, Heavy (u n) ∧ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm (u n) ≤ E) :
    ¬ Orthonormal ℂ (fun n => coreToL2 (u n)) := fun ho => by
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.mp (heavy_totallyBounded E 1) (1 / 2) (by norm_num)
  have hm : ∀ n, ∃ y ∈ t, dist (coreToL2 (u n)) y < 1 / 2 := fun n => by
    have h1 : coreToL2 (u n) ∈ ⋃ y ∈ t, Metric.ball y (1 / 2) := hc ⟨u n, ⟨(hu n).1, (hu n).2, by rw [← coreToL2_norm_sq, ho.1 n]⟩, rfl⟩
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp h1
    exact ⟨y, hy, h⟩
  choose y hy hd using hm
  have := ht.to_subtype
  obtain ⟨n, m, hnm, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨y n, hy n⟩ : t))
  have h1 : dist (coreToL2 (u n)) (coreToL2 (u m)) < 1 := by
    have h2 := hd m
    have e : y n = y m := congrArg Subtype.val he
    rw [← e] at h2
    linarith [dist_triangle_right (coreToL2 (u n)) (coreToL2 (u m)) (y n), hd n]
  have h2 : ‖coreToL2 (u n) - coreToL2 (u m)‖ ^ 2 = 2 := by
    have h3 : inner ℂ (coreToL2 (u n)) (coreToL2 (u m)) = (0 : ℂ) := ho.2 hnm
    have h4 : ‖coreToL2 (u n)‖ = 1 := ho.1 n
    have h5 : ‖coreToL2 (u m)‖ = 1 := ho.1 m
    rw [@norm_sub_sq ℂ, h3, h4, h5, map_zero]; norm_num
  rw [dist_eq_norm] at h1
  nlinarith [norm_nonneg (coreToL2 (u n) - coreToL2 (u m))]

#print axioms kin_le
#print axioms heavy_totallyBounded
#print axioms no_orthonormal_sequence
end
end FCP.LowEnergy
