import WeightRestriction
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! LOCAL CANDIDATE, not qualified. A lower bound known only on vectors of the highest transverse weight extends to a whole rotation type.

`F` is finite dimensional (in the application: the slices, at one point of the valley direction `o`, of the functions of one type).
`T` is a symmetric operator on `F` that commutes with the rotations fixing `o` (the compressed frozen energy). If `⟨T y, y⟩ ≥ m ‖y‖²`
for the vectors `y` of weight `N`, then it holds for all vectors. No spectral theory of the full operator is needed.
Linear algebra only; no statement about the Hamiltonian. -/
set_option autoImplicit false

namespace FCP.CompressionBound
open FCP.WeightRestriction
variable {ι V F : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- Every eigenspace of `T` contains a vector of weight `N`. -/
theorem exists_weight_vector {J : ι → ι → Module.End ℂ V} (hJ : Rotations J) (K : ι → ι → Module.End ℂ F) {o p : ι} (hop : p ≠ o)
    {X : Set V} (hc : ∀ v ∈ X, ∃ r : ℂ, J o p v = r • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ p → J o a v = (-Complex.I) • J p a v)
    (A : V →ₗ[ℂ] F) (hA : ∀ a b, a ≠ o → b ≠ o → ∀ w, A (J a b w) = K a b (A w))
    (hsurj : ∀ y : F, ∃ w ∈ generated J (fun _ => True) X, A w = y)
    (hK : ∀ a b, a ≠ o → b ≠ o → (K a b).IsSymmetric) {a b c d : ι} (ha : a ≠ o) (hb : b ≠ o) (hc' : c ≠ o) (hd : d ≠ o)
    {N : ℂ} (hN : ∀ v ∈ X, J a b v + J c d v = N • v) (S : Submodule ℂ F) (hS : ∀ a b, a ≠ o → b ≠ o → ∀ y ∈ S, K a b y ∈ S) (hS0 : S ≠ ⊥) :
    ∃ y ∈ S, y ≠ 0 ∧ K a b y + K c d y = N • y := by
  have hperp : ∀ a b, a ≠ o → b ≠ o → ∀ y ∈ Sᗮ, K a b y ∈ Sᗮ := fun a b ha hb y hy => by
    rw [Submodule.mem_orthogonal] at hy ⊢
    exact fun u hu => (hK a b ha hb u y).symm.trans (hy _ (hS a b ha hb u hu))
  -- some vector of `X` has an image that is not orthogonal to `S`
  have hex : ∃ v ∈ X, A v ∉ Sᗮ := by
    by_contra hno
    push Not at hno
    refine hS0 ?_
    have hle : generated J (fun a => a ≠ o) X ≤ Sᗮ.comap A :=
      generated_le hno fun a b ha hb w hw => by
        rw [Submodule.mem_comap, hA a b ha hb]; exact hperp a b ha hb _ hw
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hsurj x
    rw [generated_eq hJ hop hc hraise] at hw
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal S _).mp (hle hw) _ hx)
  obtain ⟨v, hv, hvS⟩ := hex
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) (A v)
  have hw : K a b (A v) + K c d (A v) = N • A v := by rw [← hA a b ha hb, ← hA c d hc' hd, ← map_add, hN v hv, map_smul]
  refine ⟨y, hy, fun h0 => hvS (by rw [e, h0, zero_add]; exact hz), ?_⟩
  · have h1 : K a b y + K c d y - N • y ∈ S := S.sub_mem (S.add_mem (hS a b ha hb y hy) (hS c d hc' hd y hy)) (S.smul_mem N hy)
    have h2 : K a b z + K c d z - N • z ∈ Sᗮ :=
      Sᗮ.sub_mem (Sᗮ.add_mem (hperp a b ha hb z hz) (hperp c d hc' hd z hz)) (Sᗮ.smul_mem N hz)
    have h3 : K a b y + K c d y - N • y = -(K a b z + K c d z - N • z) := by
      rw [e, map_add, map_add, smul_add] at hw
      rw [← sub_eq_zero] at hw ⊢
      rw [← hw]; abel
    have h4 : K a b y + K c d y - N • y ∈ Sᗮ := by rw [h3]; exact Sᗮ.neg_mem h2
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal S _).mp h4 _ h1))

/-- **Compression bound.** -/
theorem form_bound {J : ι → ι → Module.End ℂ V} (hJ : Rotations J) (K : ι → ι → Module.End ℂ F) {o p : ι} (hop : p ≠ o)
    {X : Set V} (hc : ∀ v ∈ X, ∃ r : ℂ, J o p v = r • v)
    (hraise : ∀ v ∈ X, ∀ a, a ≠ o → a ≠ p → J o a v = (-Complex.I) • J p a v)
    (A : V →ₗ[ℂ] F) (hA : ∀ a b, a ≠ o → b ≠ o → ∀ w, A (J a b w) = K a b (A w))
    (hsurj : ∀ y : F, ∃ w ∈ generated J (fun _ => True) X, A w = y)
    (hK : ∀ a b, a ≠ o → b ≠ o → (K a b).IsSymmetric) {a b c d : ι} (ha : a ≠ o) (hb : b ≠ o) (hc' : c ≠ o) (hd : d ≠ o)
    {N : ℂ} (hN : ∀ v ∈ X, J a b v + J c d v = N • v) (T : Module.End ℂ F) (hT : T.IsSymmetric)
    (hTK : ∀ a b, a ≠ o → b ≠ o → ∀ y, T (K a b y) = K a b (T y)) (m : ℝ)
    (hm : ∀ y : F, K a b y + K c d y = N • y → m * ‖y‖ ^ 2 ≤ (inner ℂ (T y) y).re) (y : F) :
    m * ‖y‖ ^ 2 ≤ (inner ℂ (T y) y).re := by
  let B := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have hB : ∀ i, T (B i) = (μ i : ℂ) • B i := hT.apply_eigenvectorBasis rfl
  have hμ : ∀ i, m ≤ μ i := fun i => by
    obtain ⟨x, hx, hx0, hxN⟩ := exists_weight_vector hJ K hop hc hraise A hA hsurj hK ha hb hc' hd hN
      (Module.End.eigenspace T (μ i)) (fun a b ha hb y hy => by
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        rw [hTK a b ha hb, hy, map_smul])
      (fun h => by
        have h1 : B i ∈ Module.End.eigenspace T (μ i : ℂ) := Module.End.mem_eigenspace_iff.mpr (hB i)
        rw [h, Submodule.mem_bot] at h1
        exact B.orthonormal.ne_zero i h1)
    have h2 := hm x hxN
    rw [Module.End.mem_eigenspace_iff.mp hx, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K] at h2
    have h3 : (((‖x‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h4 : 0 < ‖x‖ ^ 2 := by positivity
    exact le_of_mul_le_mul_right (h2.trans_eq (congrArg _ h3)) h4
  have e1 : inner ℂ (T y) y = ∑ i, ((μ i * ‖inner ℂ (B i) y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← B.sum_inner_mul_inner (T y) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT y (B i), hB, inner_smul_right, mul_assoc, ← inner_conj_symm y (B i), Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    exact Complex.conj_mul' _
  rw [e1, ← Complex.ofReal_sum, Complex.ofReal_re, ← B.sum_sq_norm_inner_right y, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)

#print axioms exists_weight_vector
#print axioms form_bound
end FCP.CompressionBound
