import Estimate
import WholeSpectrum

/-! LOCAL CANDIDATE, not qualified. Obligation W5.

`W h`: the gauge-invariant states that rotate exactly like the function `h`. For `h = p^m`, `p = Σ_A (x_{0A} + i x_{1A})²`: `W h` reduces the original Hamiltonian and **the spectrum of the restriction is `[0, ∞)`, for every `m`**. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.PartialWaves
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.Rotated FCP.Reducing FCP.ReducedSpectrum
open FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSNAG0 FCP.BFSSNAG2 FCP.BFSSNAG3
open FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
attribute [local instance] pairedRotationAmbient_topologicalGroup

local notation "M" => pairedAlgebraData
local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "avg" => pairedRotationHaarProjection

/-! ### One rotation. -/

/-- Each rotation of the group carries graph points of `H₀` to graph points. -/
theorem act_graph (g : PairedRotationGroup) (u : (H₀).domain) : ∃ v : (H₀).domain, (((v : P₀) : FullL2 2), ((H₀ v : P₀) : FullL2 2)) = (act g ((u : P₀) : FullL2 2), act g ((H₀ u : P₀) : FullL2 2)) := by
  let : MeasurableSpace Unit := ⊤
  have h := pairedHamiltonian_average_of_word_limits (K := Unit) (Measure.dirac ()) (fun _ v => act g v) u continuous_const continuous_const fun _ => pairedRotationL2_orbit_mem_wordClosure g _ _
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem act_physical (g : PairedRotationGroup) (v : P₀) : act g (v : FullL2 2) ∈ P₀ := by
  let S : Set P₀ := (fun x : P₀ => act g (x : FullL2 2)) ⁻¹' (P₀ : Set (FullL2 2))
  have hclosed : IsClosed S := pairedGaugeData.physicalSpace_closed.preimage ((act g).continuous.comp continuous_subtype_val)
  have hsub : ((H₀).domain : Set P₀) ⊆ S := fun u hu => by
    obtain ⟨w, hw⟩ := act_graph g ⟨u, hu⟩
    have h : ((w : P₀) : FullL2 2) = act g (u : FullL2 2) := congrArg Prod.fst hw
    change act g (u : FullL2 2) ∈ P₀
    rw [← h]; exact (w : P₀).property
  have hv : v ∈ closure ((H₀).domain : Set P₀) := by
    rw [(originalMinimalPhysicalNormalizedHamiltonian_domain_dense pairedAlgebraData pairedGaugeData).closure_eq]; exact Set.mem_univ v
  exact (closure_minimal hsub hclosed) hv

/-- A rotation on the gauge-invariant states. -/
def actP (g : PairedRotationGroup) : P₀ →L[ℂ] P₀ := onSub (act g) (act_physical g)

theorem actP_coe (g : PairedRotationGroup) (v : P₀) : ((actP g v : P₀) : FullL2 2) = act g (v : FullL2 2) := rfl

theorem actP_commutes (g : PairedRotationGroup) : Commutes H₀ (actP g) := onSub_commutes (act g) (act_physical g) (act_graph g)

/-! ### States that rotate like a function. -/

/-- A linear relation between rotated copies of `h`. -/
structure Relation (h : Boson 2 → ℂ) where
  n : ℕ
  g : Fin n → PairedRotationGroup
  c : Fin n → ℂ
  zero : ∀ x, ∑ j, c j * h (turn (space (g j)) x) = 0

/-- The same combination of rotations, on states. -/
def T (h : Boson 2 → ℂ) (r : Relation h) : P₀ →L[ℂ] P₀ := ∑ j, r.c j • actP (r.g j)

/-- **The gauge-invariant states that satisfy every relation of `h`.** -/
def W (h : Boson 2 → ℂ) : Submodule ℂ P₀ := joint (T h)

theorem T_coe (h : Boson 2 → ℂ) (r : Relation h) (v : P₀) : ((T h r v : P₀) : FullL2 2) = ∑ j, r.c j • act (r.g j) (v : FullL2 2) := by
  unfold T
  rw [_root_.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

theorem mem_W (h : Boson 2 → ℂ) (v : P₀) : v ∈ W h ↔ ∀ r : Relation h, ∑ j, r.c j • act (r.g j) (v : FullL2 2) = 0 :=
  forall_congr' fun r => by
    rw [← T_coe]; exact ⟨fun h1 => by rw [h1]; rfl, fun h1 => Subtype.ext h1⟩

theorem T_commutes (h : Boson 2 → ℂ) (r : Relation h) : Commutes H₀ (T h r) := commutes_sum r.c fun j => actP_commutes (r.g j)

/-- `h f` rotates like `h`, for invariant `f`. -/
theorem product_mem {h : Boson 2 → ℂ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) {f : SmoothCore 2} (hf : avg (coreToL2 f) = coreToL2 f) {v : P₀} (hv : (v : FullL2 2) = coreToL2 (smoothMultiplier h hh f)) : v ∈ W h := by
  rw [mem_W]
  intro r
  rw [hv, Finset.sum_congr rfl fun j _ => by rw [act_mul (r.g j) hh (fixed_all hf (r.g j)), ← map_smul], ← map_sum]
  have h0 : ∑ j, r.c j • smoothMultiplier (fun x => h (turn (space (r.g j)) x)) (hh.comp (turn_smooth _)) f = 0 := by
    ext x : 1
    have h1 : (∑ j, r.c j • smoothMultiplier (fun x => h (turn (space (r.g j)) x)) (hh.comp (turn_smooth _)) f) x = ∑ j, r.c j • smoothMultiplier (fun x => h (turn (space (r.g j)) x)) (hh.comp (turn_smooth _)) f x := by
      rw [_root_.sum_apply]; rfl
    rw [h1, Finset.sum_congr rfl fun j _ => by rw [smoothMultiplier_apply, smul_smul], ← Finset.sum_smul, r.zero x, zero_smul]; rfl
  rw [h0, map_zero]

/-! ### The polynomials. -/

/-- `h_m = p^m`. -/
abbrev wave (m : ℕ) : Boson 2 → ℂ := Wave.h 0 1 m

/-- The numbers behind the choice of `L` and `η`. All norms relative to the norm `v` of `h f`. -/
theorem numbers (m : ℕ) {E δ L η q n v nQ e₁ e₂ : ℝ} (hE : 0 ≤ E) (hL : 0 < L) (hη : 0 ≤ η) (hn : 0 ≤ n) (hq0 : 0 ≤ q) (hv : 0 ≤ v) (hq : q * n ≤ 9 * v) (hQ : nQ ≤ (E + 1) * n)
    (h1 : 72 * m * 576 ^ m * (E + 1) ≤ δ * L) (h2 : 18 * 576 ^ m * η ≤ δ) (a1 : e₁ ≤ 8 * (2 * m * (576 ^ m * q) / (4 * L)) * n) (a2 : e₂ ≤ 8 * (2 * m * (576 ^ m * q) / (4 * L)) * nQ + 576 ^ m * q * (η * n)) : e₁ ≤ δ * v ∧ e₂ ≤ δ * v := by
  set B : ℝ := 576 ^ m with hB
  have hB0 : 0 < B := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k1 : 36 * m * B * (E + 1) / L ≤ δ / 2 := by rw [div_le_div_iff₀ hL two_pos]; linarith
  have k2 : 9 * B * η ≤ δ / 2 := by linarith
  have k3 : 8 * (2 * m * (B * q) / (4 * L)) = 4 * m * B * q / L := by field_simp; ring
  rw [k3] at a1 a2
  have k4 : 4 * m * B * q / L * ((E + 1) * n) ≤ 36 * m * B * (E + 1) / L * v := by
    have : 4 * m * B * q / L * ((E + 1) * n) = 4 * m * B * (E + 1) / L * (q * n) := by ring
    rw [this]
    calc _ ≤ 4 * m * B * (E + 1) / L * (9 * v) := by gcongr
      _ = _ := by ring
  have k5 : 4 * m * B * q / L * n ≤ 4 * m * B * q / L * ((E + 1) * n) := by gcongr; nlinarith
  have k6 : 36 * m * B * (E + 1) / L * v ≤ δ / 2 * v := by gcongr
  have k7 : B * q * (η * n) ≤ δ / 2 * v := by
    calc _ = B * η * (q * n) := by ring
      _ ≤ B * η * (9 * v) := by gcongr
      _ = 9 * B * η * v := by ring
      _ ≤ _ := by gcongr
  have k8 : 0 ≤ δ / 2 * v := le_trans (by positivity) k6
  refine ⟨by linarith, ?_⟩
  have k9 : 4 * m * B * q / L * nQ ≤ 4 * m * B * q / L * ((E + 1) * n) := by gcongr
  linarith

/-- The size of `Q f`, from `Q² f ≈ E f`. -/
theorem charge_size {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {A : K →ₗ.[ℂ] K} (hs : ∀ x y : A.domain, inner ℂ (A x) (y : K) = inner ℂ (x : K) (A y)) {E η : ℝ} (hE : 0 ≤ E) (hη : η ≤ 1) (x y : A.domain) (hy : (y : K) = A x)
    (h : ‖A y - (E : ℂ) • (x : K)‖ ≤ η * ‖(x : K)‖) : ‖(y : K)‖ ≤ (E + 1) * ‖(x : K)‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e1 : ((‖(y : K)‖ ^ 2 : ℝ) : ℂ) = inner ℂ (x : K) (A y) := by
    rw [← hs x y, ← hy, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have e2 : ‖(y : K)‖ ^ 2 ≤ ‖(x : K)‖ * ‖A y‖ := by
    have : ‖(y : K)‖ ^ 2 = ‖((‖(y : K)‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [this, e1]; exact norm_inner_le_norm _ _
  have e3 : ‖A y‖ ≤ (E + 1) * ‖(x : K)‖ := by
    have h1 : A y = (A y - (E : ℂ) • (x : K)) + (E : ℂ) • (x : K) := by abel
    have h2 : ‖(E : ℂ) • (x : K)‖ = E * ‖(x : K)‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hE]
    have h3 := norm_add_le (A y - (E : ℂ) • (x : K)) ((E : ℂ) • (x : K))
    rw [← h1, h2] at h3
    nlinarith [norm_nonneg (x : K)]
  calc _ ≤ ‖(x : K)‖ * ((E + 1) * ‖(x : K)‖) := e2.trans (mul_le_mul_of_nonneg_left e3 (norm_nonneg _))
    _ ≤ _ := by nlinarith [sq_nonneg ‖(x : K)‖, mul_nonneg hE (sq_nonneg ‖(x : K)‖), mul_nonneg (mul_nonneg hE hE) (sq_nonneg ‖(x : K)‖)]

theorem charge_core_of {N : ℕ} (A : AlgebraData N) (B : A.GaugeData) (α : SpinIndex) (hg : (nativeCoreOperator A B α).graph = nativeCoreGraph A B α) (hc : (nativeCoreOperator A B α).closure = individualPhysicalOperator A B α)
    (hq : ∀ f : B.invariantCore, SpectrumCriterion.output B α f ∈ B.physicalSpace) {f : SmoothCore N} (hf : f ∈ B.invariantCore) :
    ∃ x : (individualPhysicalOperator A B α).domain, ((x : B.physicalSpace) : FullL2 N) = coreToL2 f ∧ ((individualPhysicalOperator A B α x : B.physicalSpace) : FullL2 N) = coreToL2 (A.charge α f) :=
  SpectrumCriterion.core_point_of A B α hg hc hq ⟨f, hf⟩

/-- The closed charge used below. -/
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData 0

theorem charge_core {f : SmoothCore 2} (hf : f ∈ pairedGaugeData.invariantCore) : ∃ x : (Q₀).domain, ((x : P₀) : FullL2 2) = coreToL2 f ∧ ((Q₀ x : P₀) : FullL2 2) = coreToL2 ((M).charge 0 f) := by
  have a1 := nativeCoreOperator_graph_eq pairedAlgebraData pairedGaugeData 0 fun f b => FCP.BFSSICDC0.paired_core_charge_norm 0 b f
  have a2 := paired_native_core_closure 0
  have a6 := FCP.SpectrumCriterion.output_physical 0
  exact charge_core_of pairedAlgebraData pairedGaugeData 0 a1 a2 a6 hf

theorem charge_symmetric (x y : (Q₀).domain) : inner ℂ (Q₀ x) (y : P₀) = inner ℂ (x : P₀) (Q₀ y) := by
  have := FCP.FullRotations.physical_complete
  have a3 := paired_native_selfAdjoint 0
  exact symm_of_selfAdjoint a3 x y

theorem square_points {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {A H : K →ₗ.[ℂ] K} (hAH : naturalComp A A = H) (φ : H.domain) : ∃ a b : A.domain, (a : K) = φ ∧ (b : K) = A a ∧ A b = H φ := by
  subst hAH
  exact ⟨⟨φ, naturalComp_domain_le φ.property⟩, ⟨_, naturalComp_apply_mem φ⟩, rfl, rfl, (naturalComp_apply φ).symm⟩

/-- What a trial function supplies, in any Hilbert space `V`: `f`, `Q f`, `Q² f`, `u = h f`, `Q u`, `g = h Q f`, `Q g`, `t = h Q² f`. -/
structure Trial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {K : Submodule ℂ V} (A : K →ₗ.[ℂ] K) (P : K → Prop) (m : ℕ) (E L η : ℝ) (f qf sf u qu g qg t : V) : Prop where
  xf : ∃ x : A.domain, ((x : K) : V) = f ∧ ((A x : K) : V) = qf
  xq : ∃ x : A.domain, ((x : K) : V) = qf ∧ ((A x : K) : V) = sf
  xu : ∃ x : A.domain, ((x : K) : V) = u ∧ ((A x : K) : V) = qu
  xg : ∃ x : A.domain, ((x : K) : V) = g ∧ ((A x : K) : V) = qg
  prop : ∀ v : K, (v : V) = u → P v
  pos : 0 < ‖f‖
  near : ‖sf - (E : ℂ) • f‖ ^ 2 ≤ η ^ 2 * ‖f‖ ^ 2
  low : (((L / 2) ^ 2 / 9) ^ m) ^ 2 * ‖f‖ ^ 2 ≤ 81 * ‖u‖ ^ 2
  e₁ : ‖qu - g‖ ≤ 8 * (2 * m * ((4 * L) ^ 2) ^ m / (4 * L)) * ‖f‖
  e₂ : ‖qg - t‖ ≤ 8 * (2 * m * ((4 * L) ^ 2) ^ m / (4 * L)) * ‖qf‖
  e₃ : ‖t - (E : ℂ) • u‖ ≤ ((4 * L) ^ 2) ^ m * ‖sf - (E : ℂ) • f‖

/-- **Trial functions far out exclude a bounded inverse.** -/
theorem not_regular_of_trial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {K : Submodule ℂ V} {A H : K →ₗ.[ℂ] K} (hs : ∀ x y : A.domain, inner ℂ (A x) (y : K) = inner ℂ (x : K) (A y)) (hAH : naturalComp A A = H) {P : K → Prop} (m : ℕ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ L₀ η : ℝ, 0 < η → ∃ L, L₀ ≤ L ∧ 0 < L ∧ ∃ f qf sf u qu g qg t : V, Trial A P m E L η f qf sf u qu g qg t) : ¬ RegularOn H P E := by
  refine not_regular hs (square_points hAH) hE fun δ hδ => ?_
  set η : ℝ := min 1 (δ / (18 * 576 ^ m)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : 18 * 576 ^ m * η ≤ δ := by
    have := min_le_right 1 (δ / (18 * 576 ^ m)); rw [← hη, le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨L, hL0, hL, f, qf, sf, u, qu, g, qg, t, D⟩ := h (72 * m * 576 ^ m * (E + 1) / δ) η hη0
  have hLδ : 72 * m * 576 ^ m * (E + 1) ≤ δ * L := by rw [div_le_iff₀ hδ] at hL0; linarith
  obtain ⟨xf, f1, f2⟩ := D.xf
  obtain ⟨xq, q1, q2⟩ := D.xq
  obtain ⟨xu, u1, u2⟩ := D.xu
  obtain ⟨xg, g1, g2⟩ := D.xg
  have hr := D.near
  rw [← mul_pow] at hr
  have hr' : ‖sf - (E : ℂ) • f‖ ≤ η * ‖f‖ := (abs_le_of_sq_le_sq' hr (by positivity)).2
  set q : ℝ := ((L / 2) ^ 2 / 9) ^ m with hq
  have hq0 : 0 ≤ q := by positivity
  have hRq : ((4 * L) ^ 2) ^ m = 576 ^ m * q := by rw [hq, ← mul_pow]; congr 1; ring
  have low := D.low
  rw [← mul_pow, ← hq] at low
  have hqn : q * ‖f‖ ≤ 9 * ‖u‖ := (abs_le_of_sq_le_sq' (by rw [mul_pow 9 ‖u‖]; norm_num; exact low) (by positivity)).2
  have e1 := D.e₁
  have e2 := D.e₂
  have e3 := D.e₃
  rw [hRq] at e1 e2 e3
  have hsize : ‖qf‖ ≤ (E + 1) * ‖f‖ := by
    have h1 := charge_size hs hE hη1 xf xq (Subtype.ext (q1.trans f2.symm)) (by
      change ‖((A xq : K) : V) - (E : ℂ) • ((xf : K) : V)‖ ≤ η * ‖((xf : K) : V)‖
      rw [q2, f1]; exact hr')
    change ‖((xq : K) : V)‖ ≤ (E + 1) * ‖((xf : K) : V)‖ at h1
    rwa [q1, f1] at h1
  have e4 : ‖qg - (E : ℂ) • u‖ ≤ 8 * (2 * m * (576 ^ m * q) / (4 * L)) * ‖qf‖ + 576 ^ m * q * (η * ‖f‖) :=
    (norm_sub_le_norm_sub_add_norm_sub _ t _).trans (add_le_add e2 (e3.trans (mul_le_mul_of_nonneg_left hr' (by positivity))))
  obtain ⟨r1, r2⟩ := numbers m hE hL hη0.le (norm_nonneg _) hq0 (norm_nonneg _) hqn hsize hLδ hη2 e1 e4
  refine ⟨xu, xg, D.prop _ u1, fun h0 => ?_, ?_, ?_⟩
  · have h1 : ‖u‖ = 0 := by rw [← u1, h0]; exact norm_zero
    have h2 : 0 < q := by positivity
    rw [h1, mul_zero] at hqn
    exact absurd hqn (not_le.mpr (mul_pos h2 D.pos))
  · change ‖((A xu : K) : V) - ((xg : K) : V)‖ ≤ δ * ‖((xu : K) : V)‖
    rw [u2, g1, u1]; exact r1
  · change ‖((A xg : K) : V) - (E : ℂ) • ((xu : K) : V)‖ ≤ δ * ‖((xu : K) : V)‖
    rw [g2, u1]; exact r2

/-- The trial functions of RIS1 for the energy `E`. -/
theorem far_energy {E : ℝ} (hE : 0 ≤ E) (L₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℝ, L₀ ≤ L ∧ 0 < L ∧ ∃ f ∈ pairedGaugeData.invariantCore, avg (coreToL2 f) = coreToL2 f ∧ 0 < ‖coreToL2 f‖ ∧ (∀ x : Boson 2, ‖x‖ < L / 2 ∨ 4 * L < ‖x‖ → f x = 0) ∧
    ‖coreToL2 ((M).charge 0 ((M).charge 0 f)) - (E : ℂ) • coreToL2 f‖ ^ 2 ≤ δ * ‖coreToL2 f‖ ^ 2 := by
  have h := FarTrial.far 0 (Real.sqrt (2 * E)) L₀ hδ
  have hk : Real.sqrt (2 * E) ^ 2 / 2 = E := by rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ E two_ne_zero]
  rw [hk] at h
  exact h

/-- They supply what is needed. -/
theorem trial_exists (m : ℕ) {E : ℝ} (hE : 0 ≤ E) {P : P₀ → Prop} (hP : ∀ v ∈ W (wave m), P v) (L₀ η : ℝ) (hη : 0 < η) : ∃ L, L₀ ≤ L ∧ 0 < L ∧ ∃ f qf sf u qu g qg t : FullL2 2, Trial Q₀ P m E L η f qf sf u qu g qg t := by
  obtain ⟨L, hL0, hL, f, hf, ha, hpos, hz, hr⟩ := far_energy hE L₀ (δ := η ^ 2) (by positivity)
  have hQf := FCP.HeavySplit.charge_invariant 0 hf
  have hR : 0 < 4 * L := by positivity
  have z1 : ∀ x : Boson 2, 4 * L < ‖x‖ → f x = 0 := fun x hx => hz x (Or.inr hx)
  have z2 := Estimate.charge_support 0 z1
  have z3 := Estimate.charge_support 0 z2
  exact ⟨L, hL0, hL, _, _, _, _, _, _, _, _,
    { xf := charge_core hf
      xq := charge_core hQf
      xu := charge_core (mul_invariant 0 1 m hf)
      xg := charge_core (mul_invariant 0 1 m hQf)
      prop := fun v hv => hP v (product_mem (h_smooth 0 1 m) ha hv)
      pos := hpos
      near := hr
      low := Estimate.lower m ha (by positivity) fun x hx => hz x (Or.inl hx)
      e₁ := Estimate.charge_norm 0 m f hR z1
      e₂ := Estimate.charge_norm 0 m _ hR z2
      e₃ := Estimate.mul_sub m _ f _ z3 z1 }⟩

/-- **No bounded inverse of `H₀ - E` on `W h_m` for `E ≥ 0`.** -/
theorem not_regular_wave (m : ℕ) {E : ℝ} (hE : 0 ≤ E) {P : P₀ → Prop} (hP : ∀ v ∈ W (wave m), P v) : ¬ RegularOn H₀ P E := by
  have a5 := FCP.BFSSCSQF2.paired_native_common_square 0
  exact not_regular_of_trial charge_symmetric a5 m hE (trial_exists m hE hP)

#print axioms act_graph
#print axioms mem_W
#print axioms T_commutes
#print axioms product_mem
#print axioms not_regular_wave
end
end FCP.PartialWaves
