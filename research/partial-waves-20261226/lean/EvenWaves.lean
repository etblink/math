import PartialWaves
import ThirtySixPlanes

/-! LOCAL CANDIDATE, not qualified. The statements P1, P2 and P3.

`spectrum_eq`: for every `m` the spectrum of the original Hamiltonian on the gauge-invariant states that rotate like `(Σ_A (x_{0A} + i x_{1A})²)^m` is `[0, ∞)`. `orthogonal`: these subspaces are orthogonal for different `m`. `zero_wave`: for `m = 0` they are the rotation-invariant states. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.EvenWaves
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.Rotated FCP.Reducing FCP.ReducedSpectrum FCP.PartialWaves
open FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
attribute [local instance] pairedRotationAmbient_topologicalGroup

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "avg" => pairedRotationHaarProjection

/-! ### Self-adjoint operators: spectrum and approximate eigenvectors. -/
section Abstract
open LinearPMap
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A self-adjoint `A` with `A - E` bounded below, `E` real, maps onto. -/
theorem onto_of_bounded {A : K →ₗ.[ℂ] K} (hA : IsSelfAdjoint A) {E c : ℝ} (hc : 0 < c) (hb : ∀ u : A.domain, c * ‖(u : K)‖ ≤ ‖A u - (E : ℂ) • (u : K)‖) (y : K) : ∃ u : A.domain, A u - (E : ℂ) • (u : K) = y := by
  let R : A.domain →ₗ[ℂ] K := A.toFun - (E : ℂ) • A.domain.subtype
  have hR : ∀ u, R u = A u - (E : ℂ) • (u : K) := fun u => rfl
  have hclosed : IsClosed (LinearMap.range R : Set K) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hy
    choose u hu using fun n => LinearMap.mem_range.mp (hs n)
    have hC : CauchySeq fun n => ((u n : A.domain) : K) := by
      have h1 := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h1 (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h2 := hN m hm n hn
      have h3 := hb (u m - u n)
      rw [← hR, _root_.map_sub, hu, hu] at h3
      rw [dist_eq_norm] at h2 ⊢
      exact lt_of_mul_lt_mul_left (h3.trans_lt h2) hc.le
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
    have hAu : Filter.Tendsto (fun n => A (u n)) Filter.atTop (nhds (y + (E : ℂ) • x)) := by
      have : (fun n => A (u n)) = fun n => s n + (E : ℂ) • ((u n : A.domain) : K) := funext fun n => by rw [← hu, hR, sub_add_cancel]
      rw [this]; exact hlim.add (hx.const_smul _)
    have hg : ((x, y + (E : ℂ) • x) : K × K) ∈ A.graph := hA.isClosed.mem_of_tendsto (hx.prodMk_nhds hAu) (Filter.Eventually.of_forall fun n => A.mem_graph (u n))
    obtain ⟨v, hv, hAv⟩ := (LinearPMap.mem_graph_iff A).mp hg
    refine ⟨v, ?_⟩
    rw [hR, hAv, hv]; simp
  have hbot : (LinearMap.range R)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h1 : ∀ u : A.domain, inner ℂ ((E : ℂ) • y) (u : K) = inner ℂ y (A u) := fun u => by
      have h2 := Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self R u) hy
      rw [hR, inner_sub_right, inner_smul_right, sub_eq_zero] at h2
      rw [inner_smul_left, Complex.conj_ofReal, h2]
    obtain ⟨v, hv, hAv⟩ := mem_of_weak hA h1
    have h3 := hb v
    rw [hAv, hv, sub_self, norm_zero] at h3
    exact norm_eq_zero.mp (le_antisymm (by by_contra h; push Not at h; nlinarith) (norm_nonneg _))
  have : CompleteSpace (LinearMap.range R) := hclosed.isComplete.completeSpace_coe
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp ((Submodule.orthogonal_eq_bot_iff).mp hbot) y
  exact ⟨u, hu⟩

/-- Real points of the spectrum of a self-adjoint operator have approximate eigenvectors. -/
theorem approximate {A : K →ₗ.[ℂ] K} (hA : IsSelfAdjoint A) {E : ℝ} (h : (E : ℂ) ∈ spectrumSet A) {ε : ℝ} (hε : 0 < ε) : ∃ u : A.domain, ‖(u : K)‖ = 1 ∧ ‖A u - (E : ℂ) • (u : K)‖ < ε := by
  by_contra hc
  push Not at hc
  refine h ((inResolventSet_iff A _).mpr ⟨ε, hε, fun u => ?_, onto_of_bounded hA hε ?_⟩)
  all_goals
    have key : ∀ u : A.domain, ε * ‖(u : K)‖ ≤ ‖A u - (E : ℂ) • (u : K)‖ := fun u => by
      by_cases h0 : ‖(u : K)‖ = 0
      · rw [h0, mul_zero]; exact norm_nonneg _
      have hp : 0 < ‖(u : K)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hn : ‖((‖(u : K)‖⁻¹ : ℝ) : ℂ)‖ = ‖(u : K)‖⁻¹ := by rw [Complex.norm_real, norm_inv, norm_norm]
      have h1 := hc (((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u) (by
        change ‖((‖(u : K)‖⁻¹ : ℝ) : ℂ) • (u : K)‖ = 1
        rw [norm_smul, hn, inv_mul_cancel₀ hp.ne'])
      have h2 : A (((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u) - (E : ℂ) • ((((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u : A.domain) : K) = ((‖(u : K)‖⁻¹ : ℝ) : ℂ) • (A u - (E : ℂ) • (u : K)) := by
        rw [A.map_smul, smul_sub, smul_comm]; rfl
      rw [h2, norm_smul, hn, inv_mul_eq_div, le_div_iff₀ hp] at h1
      exact h1
  · exact key u
  · exact key
end Abstract

/-! ### P1. -/

/-- The orthogonal projection onto `W h_m`. -/
def proj (m : ℕ) : P₀ →L[ℂ] P₀ :=
  haveI := FCP.FullRotations.physical_complete
  jointProj (T (wave m))

theorem proj_iff (m : ℕ) (v : P₀) : proj m v = v ↔ v ∈ W (wave m) :=
  haveI := FCP.FullRotations.physical_complete
  jointProj_eq_self _ v

theorem proj_idem (m : ℕ) (v : P₀) : proj m (proj m v) = proj m v :=
  haveI := FCP.FullRotations.physical_complete
  jointProj_idem _ v

theorem proj_symm (m : ℕ) (v w : P₀) : inner ℂ (proj m v) w = inner ℂ v (proj m w) :=
  haveI := FCP.FullRotations.physical_complete
  jointProj_symm _ v w

/-- **`W h_m` reduces the original Hamiltonian.** -/
theorem proj_commutes (m : ℕ) : Commutes H₀ (proj m) := by
  have := FCP.FullRotations.physical_complete
  have h1 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint pairedAlgebraData pairedGaugeData
  exact commutes_joint h1 (T_commutes (wave m))

/-- **The original Hamiltonian on `W h_m`:** domain `dom H₀ ∩ W h_m`. -/
def Hwave (m : ℕ) := part H₀ (proj m) (proj_commutes m)

theorem Hwave_selfAdjoint (m : ℕ) :
    have := FCP.FullRotations.physical_complete
    have : CompleteSpace (fixed (proj m)) := (fixed_closed _).isComplete.completeSpace_coe
    IsSelfAdjoint (Hwave m) := by
  have := FCP.FullRotations.physical_complete
  have h1 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint pairedAlgebraData pairedGaugeData
  exact part_selfAdjoint h1 (proj_idem m) (proj_symm m) (proj_commutes m)

theorem regular_wave (m : ℕ) (E : ℝ) : RegularOn H₀ (fun v => proj m v = v) E ↔ E < 0 := by
  constructor
  · intro h
    by_contra hE
    exact not_regular_wave m (not_lt.mp hE) (fun v hv => (proj_iff m v).mpr hv) h
  · intro hE
    have h1 := (FCP.SpectrumIff.main_theorem E).mpr hE
    exact regular_part (proj_idem m) (proj_commutes m) h1

/-- **P1. In every even partial wave the spectrum is `[0, ∞)`.** -/
theorem spectrum_eq (m : ℕ) : spectrumSet (Hwave m) = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  have := FCP.FullRotations.physical_complete
  have h1 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint pairedAlgebraData pairedGaugeData
  exact spectrum_part h1 (proj_idem m) (proj_symm m) (proj_commutes m) (regular_wave m)

/-- Approximate eigenvectors of that rotation type, for every `E ≥ 0`. -/
theorem near (m : ℕ) {E : ℝ} (hE : 0 ≤ E) {ε : ℝ} (hε : 0 < ε) : ∃ u : (H₀).domain, ‖(u : P₀)‖ = 1 ∧ (u : P₀) ∈ W (wave m) ∧ ‖H₀ u - (E : ℂ) • (u : P₀)‖ < ε := by
  have := FCP.FullRotations.physical_complete
  have h0 : CompleteSpace (fixed (proj m)) := (fixed_closed _).isComplete.completeSpace_coe
  have h1 : (E : ℂ) ∈ spectrumSet (Hwave m) := by rw [spectrum_eq]; exact ⟨Complex.ofReal_im E, by rw [Complex.ofReal_re]; exact hE⟩
  obtain ⟨u, h2, h3⟩ := approximate (Hwave_selfAdjoint m) h1 hε
  exact ⟨⟨_, u.2⟩, h2, (proj_iff m _).mp (u : fixed (proj m)).2, h3⟩

/-! ### Eigenvalues of one rotation, P2 and P3. -/

theorem turn_one (x : Boson 2) : turn (space 1) x = x := by
  ext q
  obtain ⟨k, C⟩ := q
  rw [turn_apply, show space 1 = (1 : Matrix SpaceIndex SpaceIndex ℝ) from rfl, Finset.sum_eq_single k]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro l _ hl; rw [Matrix.one_apply_ne hl, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem act_one (v : FullL2 2) : act 1 v = v := pairedRotationL2_one v

/-- If a rotation multiplies `h` by a number, it multiplies every state of `W h` by the same number. -/
theorem eigen {h : Boson 2 → ℂ} {g : PairedRotationGroup} {c : ℂ} (hg : ∀ x, h (turn (space g) x) = c * h x) {v : P₀} (hv : v ∈ W h) : act g (v : FullL2 2) = c • (v : FullL2 2) := by
  have hz : ∀ x, ∑ j : Fin 2, (![1, -c] : Fin 2 → ℂ) j * h (turn (space ((![g, 1] : Fin 2 → PairedRotationGroup) j)) x) = 0 := fun x => by
    rw [Fin.sum_univ_two]
    change 1 * h (turn (space g) x) + -c * h (turn (space 1) x) = 0
    rw [hg, turn_one]; ring
  have h1 := (mem_W h v).mp hv ⟨2, ![g, 1], ![1, -c], hz⟩
  have h2 : ∑ j : Fin 2, (![1, -c] : Fin 2 → ℂ) j • act ((![g, 1] : Fin 2 → PairedRotationGroup) j) (v : FullL2 2) = 0 := h1
  rw [Fin.sum_univ_two] at h2
  change (1 : ℂ) • act g (v : FullL2 2) + (-c) • act 1 (v : FullL2 2) = 0 at h2
  rw [act_one, one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h2
  exact h2

/-- `e₀ + i e₁`, and what a matrix makes of it. -/
def z (l : Fin 9) : ℂ := (if l = 0 then 1 else 0) + Complex.I * (if l = 1 then 1 else 0)
def col (l : Fin 9) : Matrix SpaceIndex SpaceIndex ℝ →+ ℂ where
  toFun A := (A l 0 : ℂ) + Complex.I * (A l 1 : ℂ)
  map_zero' := by simp
  map_add' A B := by rw [Matrix.add_apply, Matrix.add_apply]; push_cast; ring

theorem col_mul (l : Fin 9) (A B : Matrix SpaceIndex SpaceIndex ℝ) : col l (A * B) = ∑ k, (A l k : ℂ) * col k B := by
  change (((A * B) l 0 : ℝ) : ℂ) + Complex.I * (((A * B) l 1 : ℝ) : ℂ) = ∑ k, (A l k : ℂ) * ((B k 0 : ℂ) + Complex.I * (B k 1 : ℂ))
  rw [Matrix.mul_apply, Matrix.mul_apply]; push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem col_generator (t : ℝ) (l : Fin 9) : ∑ k, (((t • QuarterTurn.G (0 : SpaceIndex) 1) l k : ℝ) : ℂ) * z k = (t * Complex.I) * z l := by
  have h : ∀ k : Fin 9, (((t • QuarterTurn.G (0 : SpaceIndex) 1) l k : ℝ) : ℂ) = t * ((if l = 0 then 1 else 0) * (if k = 1 then 1 else 0) - (if l = 1 then 1 else 0) * (if k = 0 then 1 else 0)) := fun k => by
    rw [Matrix.smul_apply, QuarterTurn.G, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply, smul_eq_mul]
    push_cast
    by_cases h0 : l = 0 <;> by_cases h1 : l = 1 <;> by_cases k0 : k = 0 <;> by_cases k1 : k = 1 <;> simp [h0, h1, k0, k1, eq_comm]
  simp only [h]
  have e : ∀ k : Fin 9, (t : ℂ) * ((if l = 0 then 1 else 0) * (if k = 1 then 1 else 0) - (if l = 1 then 1 else 0) * (if k = 0 then 1 else 0)) * z k = (if k = 1 then (t : ℂ) * (if l = 0 then 1 else 0) * z 1 else 0) - (if k = 0 then (t : ℂ) * (if l = 1 then 1 else 0) * z 0 else 0) := fun k => by
    by_cases k0 : k = 0
    · subst k0; simp
    · by_cases k1 : k = 1
      · subst k1; simp
      · simp [k0, k1]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have z0 : z 0 = 1 := by simp [z]
  have z1 : z 1 = Complex.I := by simp [z]
  rw [z0, z1]; unfold z
  by_cases h0 : l = 0
  · subst h0; simp
  · by_cases h1 : l = 1
    · subst h1; simp
      linear_combination (-(t : ℂ)) * Complex.I_mul_I
    · simp [h0, h1]

theorem col_pow (t : ℝ) (n : ℕ) (l : Fin 9) : col l ((t • QuarterTurn.G (0 : SpaceIndex) 1) ^ n) = (t * Complex.I) ^ n * z l := by
  induction n generalizing l with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    change (((1 : Matrix SpaceIndex SpaceIndex ℝ) l 0 : ℝ) : ℂ) + Complex.I * (((1 : Matrix SpaceIndex SpaceIndex ℝ) l 1 : ℝ) : ℂ) = z l
    rw [Matrix.one_apply, Matrix.one_apply]; unfold z; split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ', col_mul, Finset.sum_congr rfl fun k _ => by rw [ih k]]
    calc _ = (t * Complex.I) ^ n * ∑ k, (((t • QuarterTurn.G (0 : SpaceIndex) 1) l k : ℝ) : ℂ) * z k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [col_generator, pow_succ]; ring

/-- **The rotation by `t` in the plane `(0, 1)` multiplies `e₀ + i e₁` by `e^{it}`.** -/
theorem col_exp (t : ℝ) (l : Fin 9) : col l (NormedSpace.exp (t • QuarterTurn.G (0 : SpaceIndex) 1)) = Complex.exp (t * Complex.I) * z l := by
  have hc : Continuous (col l) := by
    change Continuous fun A : Matrix SpaceIndex SpaceIndex ℝ => (A l 0 : ℂ) + Complex.I * (A l 1 : ℂ)
    exact (Complex.continuous_ofReal.comp (continuous_id.matrix_elem l 0)).add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.matrix_elem l 1)))
  have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • QuarterTurn.G (0 : SpaceIndex) 1)
  simp only [NormedSpace.expSeries_apply_eq] at h0
  have h1 := h0.map (col l) hc
  have h2 : (col l ∘ fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • QuarterTurn.G (0 : SpaceIndex) 1) ^ n) = fun n => (t * Complex.I) ^ n / (n.factorial : ℂ) * z l := by
    funext n
    have h3 : ∀ (a : ℝ) (A : Matrix SpaceIndex SpaceIndex ℝ), col l (a • A) = (a : ℂ) * col l A := fun a A => by
      change (((a • A) l 0 : ℝ) : ℂ) + Complex.I * (((a • A) l 1 : ℝ) : ℂ) = (a : ℂ) * ((A l 0 : ℂ) + Complex.I * (A l 1 : ℂ))
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; push_cast; ring
    rw [Function.comp, h3, col_pow]; push_cast; ring
  rw [h2] at h1
  have h4 := (NormedSpace.expSeries_div_hasSum_exp (t * Complex.I : ℂ)).mul_right (z l)
  rw [← Complex.exp_eq_exp_ℂ] at h4
  exact h1.unique h4

/-- For every angle some rotation of the group multiplies `h_m` by `e^{2imt}`. -/
theorem exists_phase (t : ℝ) : ∃ g : PairedRotationGroup, ∀ (m : ℕ) (x : Boson 2), wave m (turn (space g) x) = (Complex.exp (t * Complex.I) ^ 2) ^ m * wave m x := by
  obtain ⟨g, hg, hs, -, -⟩ := FCP.FullRotations.all_planes 0 1 (by decide) t
  refine ⟨⟨g, Subgroup.le_topologicalClosure _ hg⟩, fun m x => ?_⟩
  have hw : ∀ C : Fin 3, Wave.w 0 1 (turn (space ⟨g, Subgroup.le_topologicalClosure _ hg⟩) x) C = Complex.exp (t * Complex.I) * Wave.w 0 1 x C := fun C => by
    have h1 : ∀ k : Fin 9, (turn (space ⟨g, Subgroup.le_topologicalClosure _ hg⟩) x) (k, C) = ∑ l : Fin 9, (NormedSpace.exp (t • QuarterTurn.G (0 : SpaceIndex) 1) : Matrix SpaceIndex SpaceIndex ℝ) l k * x (l, C) := fun k => by
      rw [← hs]; exact turn_apply _ x k C
    unfold Wave.w
    rw [h1, h1]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc _ = ∑ l : Fin 9, col l (NormedSpace.exp (t • QuarterTurn.G (0 : SpaceIndex) 1)) * (x (l, C) : ℂ) := Finset.sum_congr rfl fun l _ => by
          change _ = (((NormedSpace.exp (t • QuarterTurn.G (0 : SpaceIndex) 1) : Matrix SpaceIndex SpaceIndex ℝ) l 0 : ℂ) + Complex.I * ((NormedSpace.exp (t • QuarterTurn.G (0 : SpaceIndex) 1) : Matrix SpaceIndex SpaceIndex ℝ) l 1 : ℂ)) * (x (l, C) : ℂ)
          ring
      _ = Complex.exp (t * Complex.I) * ∑ l : Fin 9, z l * (x (l, C) : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [col_exp]; ring
      _ = _ := by
          congr 1
          have : ∀ l : Fin 9, z l * (x (l, C) : ℂ) = (if l = 0 then (x (l, C) : ℂ) else 0) + (if l = 1 then Complex.I * (x (l, C) : ℂ) else 0) := fun l => by unfold z; split_ifs <;> ring
          rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  unfold wave Wave.h Wave.p
  rw [← mul_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun C _ => by rw [hw]; ring

/-- **P2. Different even partial waves are orthogonal.** -/
theorem orthogonal {m n : ℕ} (hmn : m ≠ n) {v w : P₀} (hv : v ∈ W (wave m)) (hw : w ∈ W (wave n)) : inner ℂ v w = 0 := by
  have hd : ((n : ℝ) - m) ≠ 0 := sub_ne_zero.mpr fun h => hmn (Nat.cast_injective h).symm
  obtain ⟨g, hg⟩ := exists_phase (Real.pi / (2 * ((n : ℝ) - m)))
  set t : ℝ := Real.pi / (2 * ((n : ℝ) - m)) with ht
  have h1 := eigen (hg m) hv
  have h2 := eigen (hg n) hw
  let U : FullL2 2 →ₗᵢ[ℂ] FullL2 2 := ⟨(act g).toLinearMap, pairedRotationL2_norm (g : RotationAmbient)⟩
  have h3 : inner ℂ (act g (v : FullL2 2)) (act g (w : FullL2 2)) = inner ℂ (v : FullL2 2) (w : FullL2 2) := U.inner_map_map _ _
  rw [h1, h2, inner_smul_left, inner_smul_right, ← mul_assoc] at h3
  have h4 : (starRingEnd ℂ) ((Complex.exp (t * Complex.I) ^ 2) ^ m) * (Complex.exp (t * Complex.I) ^ 2) ^ n = -1 := by
    rw [map_pow, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [← Complex.exp_nat_mul]
    rw [← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    have hd' : ((n : ℂ) - m) ≠ 0 := by exact_mod_cast hd
    rw [ht]; push_cast; field_simp; ring
  rw [h4] at h3
  have h5 : inner ℂ (v : FullL2 2) (w : FullL2 2) = (0 : ℂ) := by linear_combination (-1 / 2 : ℂ) * h3
  exact h5

/-- **P3. For `m = 0` these are the rotation-invariant states of RIS1.** -/
theorem zero_wave (v : P₀) : v ∈ W (wave 0) ↔ avg (v : FullL2 2) = (v : FullL2 2) := by
  have h0 : ∀ x, wave 0 x = 1 := fun x => pow_zero _
  constructor
  · intro hv
    have h1 : (v : FullL2 2) ∈ pairedRotationFixedSpace := fun g => by
      have := eigen (h := wave 0) (g := g) (c := 1) (fun x => by rw [h0, h0, one_mul]) hv
      rw [one_smul] at this; exact this
    rw [← pairedRotationHaarProjection_range_eq_fixed] at h1
    obtain ⟨w, hw⟩ := h1
    have hw' : avg w = (v : FullL2 2) := hw
    rw [← hw', pairedRotationHaarProjection_idempotent]
  · intro hv
    rw [mem_W]
    intro r
    have h1 := r.zero 0
    simp only [h0, mul_one] at h1
    rw [Finset.sum_congr rfl fun j _ => by rw [fixed_all hv (r.g j)], ← Finset.sum_smul, h1, zero_smul]

#print axioms spectrum_eq
#print axioms Hwave_selfAdjoint
#print axioms near
#print axioms orthogonal
#print axioms zero_wave
end
end FCP.EvenWaves
