import SliceTurn

/-! LOCAL CANDIDATE, not qualified. Obligation D3 of `PROOF_OBLIGATION_ODD`, abstract carrier: the component in the lowest level vanishes for a function of odd type.

Hypotheses are those of a highest-weight function `f` of type `(ℓ,0,0,0)`, `ℓ` odd, that is invariant under the colour half-turns reversing the frozen colour. Gauge invariance is not assumed for other colour rotations. -/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace FCP.OddAverage
noncomputable section
open MeasureTheory OAI.BFSSQuantum FCP.GaussianGap FCP.FibreGap FCP.SliceGap FCP.SliceBound FCP.HalfTurnPhase FCP.HalfTurnFlow FCP.SliceTurn FCP.LowestLevel FCP.LightInvariants FCP.LevelSymmetry FCP.TurnedLevel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {θ : Fin 16 → Fin 3 → F →L[ℂ] F} (car : ∀ α β a b y, θ α a (θ β b y) + θ β b (θ α a y) = if α = β ∧ a = b then y else 0) (sa : ∀ α a x y, inner ℂ (θ α a x) y = inner ℂ x (θ α a y))
variable (r : ℝ) (c : Fin 3)

/-- The fermion part of the rotation generator. -/
def Q (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (c : Fin 3) (i j : Fin 9) : Module.End ℂ F := (1 / 8 : ℂ) • (biv (lin (fam θ (c.succAbove 0))) i j + biv (lin (fam θ (c.succAbove 1))) i j + biv (lin (fam θ c)) i j)

/-- `i J_{ij} f`. -/
def gen (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (c : Fin 3) (i j : Fin 9) (f : B → F) (x : B) : F := fderiv ℝ f x (field i j x) + Q θ c i j (f x)

theorem linear_continuous (T : Module.End ℂ F) : Continuous T := (LinearMap.toContinuousLinearMap T).continuous

theorem avg_linear (ω : ℝ) (T : Module.End ℂ F) {φ : B → F} (h : Continuous φ) (hs : HasCompactSupport φ) (s : Par act) : avg r c ω (fun x => T (φ x)) s = T (avg r c ω φ s) := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have h1 := ((LinearMap.toContinuousLinearMap T).restrictScalars ℝ).integral_comp_comm (avg_integrable r c ω h hs s)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) h1
  exact (((LinearMap.toContinuousLinearMap T).restrictScalars ℝ).map_smul (g ω z) (φ (emb 8 r c (join act (z, s))))).symm

theorem avg_gen (ω : ℝ) {f : B → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (s : Par act) : avg r c ω (gen θ c i j f) s = Q θ c i j (avg r c ω f s) := by
  have c1 : Continuous fun x => fderiv ℝ f x (field i j x) := (hf.continuous_fderiv one_ne_zero).clm_apply (field i j).continuous
  have s1 : HasCompactSupport fun x => fderiv ℝ f x (field i j x) := (hs.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by
    change fderiv ℝ f x (field i j x) = 0
    rw [show fderiv ℝ f x = 0 from h0]; rfl)
  have c2 : Continuous fun x => Q θ c i j (f x) := (linear_continuous _).comp hf.continuous
  have s2 : HasCompactSupport fun x => Q θ c i j (f x) := hs.comp_left (g := Q θ c i j) (map_zero _)
  have h1 : avg r c ω (gen θ c i j f) s = avg r c ω (fun x => fderiv ℝ f x (field i j x)) s + avg r c ω (fun x => Q θ c i j (f x)) s := by
    unfold avg
    rw [← integral_add (avg_integrable r c ω c1 s1 s) (avg_integrable r c ω c2 s2 s)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => smul_add _ _ _)
  rw [h1, avg_field r c ω hf hs hi hj s, zero_add, avg_linear r c ω _ hf.continuous hs s]

include car in
omit [FiniteDimensional ℂ F] in
theorem end_sq (a : Fin 3) (α : Fin 16) : lin (fam θ a) α * lin (fam θ a) α = 1 := LinearMap.ext fun y => sq_fam car a α y
include car in
omit [FiniteDimensional ℂ F] in
theorem end_same (a : Fin 3) (α β : Fin 16) (h : α ≠ β) : lin (fam θ a) α * lin (fam θ a) β = -(lin (fam θ a) β * lin (fam θ a) α) := LinearMap.ext fun y => anti_same car a α β h y
include car in
omit [FiniteDimensional ℂ F] in
theorem end_anti (a b : Fin 3) (h : a ≠ b) (α β : Fin 16) : lin (fam θ a) α * lin (fam θ b) β = -(lin (fam θ b) β * lin (fam θ a) α) := LinearMap.ext fun y => anti_fam car h α β y

include car sa in
/-- What commutes with the coupling commutes with the projection on the lowest level. -/
theorem low_comm {T : Module.End ℂ F} (h : T * X (lin (fam θ (c.succAbove 0))) (lin (fam θ (c.succAbove 1))) = X (lin (fam θ (c.succAbove 0))) (lin (fam θ (c.succAbove 1))) * T) (y : F) : low θ c (T y) = T (low θ c y) :=
  (level_comm (sgn_sq c) (sq_fam car _) (sq_fam car _) (anti_same car _) (anti_same car _) (anti_fam car (ne01 c)) (fam_symm sa _) (fam_symm sa _) h y).symm

include car in
omit [FiniteDimensional ℂ F] in
theorem Q_comm {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) : Q θ c i j * X (lin (fam θ (c.succAbove 0))) (lin (fam θ (c.succAbove 1))) = X (lin (fam θ (c.succAbove 0))) (lin (fam θ (c.succAbove 1))) * Q θ c i j := by
  have h1 := generator_commutes (end_sq car (c.succAbove 0)) (end_same car (c.succAbove 0)) (end_sq car (c.succAbove 1)) (end_same car (c.succAbove 1)) (end_anti car _ _ (ne01 c)) (end_anti car _ c (Fin.succAbove_ne c 0)) (end_anti car _ c (Fin.succAbove_ne c 1)) hi hj hij
  unfold Q
  rw [smul_mul_assoc, h1, mul_smul_comm]

include car sa in
/-- The projection on the lowest level commutes with the rotations fixing axis 8. -/
theorem low_Q {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) (y : F) : low θ c (Q θ c i j y) = Q θ c i j (low θ c y) := low_comm car sa c (Q_comm car c hi hj hij) y

include car sa in
/-- **The vanishing of the component is stable under the rotations fixing axis 8.** -/
theorem stable (ω : ℝ) {f : B → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) (s : Par act) (h : low θ c (avg r c ω f s) = 0) : low θ c (avg r c ω (gen θ c i j f) s) = 0 := by
  rw [avg_gen r c ω hf hs hi hj, low_Q car sa c hi hj hij, h, map_zero]

/-- The 24 pairs, last factor first. -/
def pairs (a b d : Fin 16 → Module.End ℂ F) : List (Module.End ℂ F) := (((List.finRange 8).map (K a)) ++ ((List.finRange 8).map (K b)) ++ ((List.finRange 8).map (K d))).reverse

omit [FiniteDimensional ℂ F] in
theorem pairs_prod (a b d : Fin 16 → Module.End ℂ F) : ((pairs a b d).reverse.map (factor Real.pi)).prod = (((√2 / 2 : ℝ) : ℂ) ^ 24) • (rot a * rot b * rot d) := by
  unfold pairs
  rw [List.reverse_reverse, factor_prod]
  simp only [List.map_append, List.prod_append, List.map_map, List.length_append, List.length_map, List.length_finRange]
  rfl

omit [FiniteDimensional ℂ F] in
theorem pairs_sum (a b d : Fin 16 → Module.End ℂ F) : (pairs a b d).sum = ∑ u, K a u + ∑ u, K b u + ∑ u, K d u := by
  unfold pairs
  rw [List.sum_reverse, List.sum_append, List.sum_append]
  have h : ∀ m : Fin 16 → Module.End ℂ F, ((List.finRange 8).map (K m)).sum = ∑ u, K m u := fun m => (Fin.sum_univ_def _).symm
  rw [h, h, h]

omit [FiniteDimensional ℂ F] in
theorem half_power : ((√2 / 2 : ℝ) : ℂ) ^ 24 = (4096 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_pow, div_pow, show (√2 : ℝ) ^ 24 = ((√2) ^ 2) ^ 12 by rw [← pow_mul], Real.sq_sqrt zero_le_two]; norm_num

omit [FiniteDimensional ℂ F] in
/-- The pairs commute and have square `-1`. -/
theorem pairs_ok {a b d : Fin 16 → Module.End ℂ F} (sa : ∀ α, a α * a α = 1) (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α)) (sb : ∀ α, b α * b α = 1) (cb : ∀ α β, α ≠ β → b α * b β = -(b β * b α)) (sd : ∀ α, d α * d α = 1) (cd : ∀ α β, α ≠ β → d α * d β = -(d β * d α))
    (cab : ∀ α β, a α * b β = -(b β * a α)) (cad : ∀ α β, a α * d β = -(d β * a α)) (cbd : ∀ α β, b α * d β = -(d β * b α)) :
    (∀ T ∈ pairs a b d, T * T = -1) ∧ (pairs a b d).Pairwise (fun T T' => T * T' = T' * T) := by
  have cross : ∀ {m m' : Fin 16 → Module.End ℂ F}, (∀ α β, m α * m' β = -(m' β * m α)) → ∀ u v, K m u * K m' v = K m' v * K m u := fun {m m'} h u v => by
    have h2 : ∀ α β γ, m α * m β * m' γ = m' γ * (m α * m β) := fun α β γ => by rw [mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    rw [K_eq, K_eq, ← mul_assoc, h2, mul_assoc, h2, mul_assoc]
  have hall : ∀ T ∈ pairs a b d, (∃ u, T = K a u) ∨ (∃ u, T = K b u) ∨ ∃ u, T = K d u := fun T hT => by
    unfold pairs at hT
    simp only [List.mem_reverse, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hT
    rcases hT with (⟨u, h⟩ | ⟨u, h⟩) | ⟨u, h⟩
    exacts [Or.inl ⟨u, h.symm⟩, Or.inr (Or.inl ⟨u, h.symm⟩), Or.inr (Or.inr ⟨u, h.symm⟩)]
  refine ⟨fun T hT => ?_, List.pairwise_iff_forall_sublist.mpr fun {T T'} hs => ?_⟩
  · rcases hall T hT with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
    exacts [K_sq sa ca u, K_sq sb cb u, K_sq sd cd u]
  · have h1 := hall T (hs.subset List.mem_cons_self)
    have h2 := hall T' (hs.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases h1 with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases h2 with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    exacts [K_comm sa ca u v, cross cab u v, cross cad u v, (cross cab v u).symm, K_comm sb cb u v, cross cbd u v, (cross cad v u).symm, (cross cbd v u).symm, K_comm sd cd u v]

/-- The 24 factors for the turned colours. -/
def triple (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (c : Fin 3) (u v : ℝ) : Module.End ℂ F := rot (lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) * rot (lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) * rot (lin (fam θ c))

omit [FiniteDimensional ℂ F] in
theorem rescale {T : Module.End ℂ F} {y z : F} (h : (((√2 / 2 : ℝ) : ℂ) ^ 24) • T y = (-1 : ℂ) • z) : T y = -((4096 : ℂ) • z) := by
  rw [half_power] at h
  have h4 := congrArg (fun w : F => (4096 : ℂ) • w) h
  simp only [smul_smul] at h4
  rw [mul_inv_cancel₀ (by norm_num), one_smul] at h4
  exact h4.trans (by module)

/-- **The space turn by `π` on a function of odd type**, at every point, for any three Clifford families. -/
theorem turned_families {a b d : Fin 16 → Module.End ℂ F} (sa : ∀ α, a α * a α = 1) (ca : ∀ α β, α ≠ β → a α * a β = -(a β * a α)) (sb : ∀ α, b α * b α = 1) (cb : ∀ α β, α ≠ β → b α * b β = -(b β * b α)) (sd : ∀ α, d α * d α = 1) (cd : ∀ α β, α ≠ β → d α * d β = -(d β * d α))
    (cab : ∀ α β, a α * b β = -(b β * a α)) (cad : ∀ α β, a α * d β = -(d β * a α)) (cbd : ∀ α β, b α * d β = -(d β * b α)) {f : B → F} (hf : ContDiff ℝ 1 f) {μ : ℂ} (hμ : Complex.exp (μ * Real.pi) = -1)
    (eigen : ∀ x, fderiv ℝ f x (field 8 7 x) + (1 / 8 : ℂ) • (biv a 8 7 + biv b 8 7 + biv d 8 7) (f x) = μ • f x) (x : B) : (rot a * rot b * rot d) (f (x + (2 : ℝ) • field 8 7 (field 8 7 x))) = -((4096 : ℂ) • f x) := by
  have ok := pairs_ok sa ca sb cb sd cd cab cad cbd
  have eQ : ∀ y, (1 / 8 : ℂ) • (biv a 8 7 + biv b 8 7 + biv d 8 7) y = (1 / 4 : ℂ) • (pairs a b d).sum y := fun y => by
    rw [pairs_sum, biv87 ca, biv87 cb, biv87 cd]
    simp only [LinearMap.add_apply, LinearMap.smul_apply]; module
  have h1 := half_flow (A := field 8 7) (field_cube (by decide)) (hf.differentiable one_ne_zero) ok.1 ok.2 (fun x => by rw [← eQ]; exact eigen x) x
  rw [hμ, pairs_prod] at h1
  exact rescale h1

section Families
variable {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
include car
omit [FiniteDimensional ℂ F]
include huv in
theorem ta_end_sq (α : Fin 16) : lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α * lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α = 1 := LinearMap.ext fun y => ta_sq (sq_fam car _) (sq_fam car _) (anti_fam car (ne01 c)) huv α y
include huv in
theorem tb_end_sq (α : Fin 16) : lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α * lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α = 1 := LinearMap.ext fun y => tb_sq (sq_fam car _) (sq_fam car _) (anti_fam car (ne01 c)) huv α y
theorem ta_end (α β : Fin 16) (h : α ≠ β) : lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α * lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) β = -(lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) β * lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α) := LinearMap.ext fun y => ta_anti (anti_fam car (ne01 c)) (anti_same car _) (anti_same car _) α β h y
theorem tb_end (α β : Fin 16) (h : α ≠ β) : lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α * lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) β = -(lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) β * lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α) := LinearMap.ext fun y => tb_anti (anti_fam car (ne01 c)) (anti_same car _) (anti_same car _) α β h y
theorem tab_end (α β : Fin 16) : lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α * lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) β = -(lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) β * lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α) := LinearMap.ext fun y => tab_anti (sq_fam car _) (sq_fam car _) (anti_fam car (ne01 c)) (anti_same car _) (anti_same car _) α β y
theorem tac_end (α β : Fin 16) : lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α * lin (fam θ c) β = -(lin (fam θ c) β * lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α) := LinearMap.ext fun y => by
  change ta u v _ _ α (fam θ c β y) = -fam θ c β (ta u v _ _ α y)
  simp only [ta_apply, map_add, map_smul, anti_fam car (Fin.succAbove_ne c _) α β y]; module
theorem tbc_end (α β : Fin 16) : lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α * lin (fam θ c) β = -(lin (fam θ c) β * lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α) := LinearMap.ext fun y => by
  change tb u v _ _ α (fam θ c β y) = -fam θ c β (tb u v _ _ α y)
  simp only [tb_apply, map_sub, map_smul, anti_fam car (Fin.succAbove_ne c _) α β y]; module
end Families

include car in
theorem turned {f : B → F} (hf : ContDiff ℝ 1 f) {μ : ℂ} (hμ : Complex.exp (μ * Real.pi) = -1) (eigen : ∀ x, gen θ c 8 7 f x = μ • f x) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (x : B) :
    triple θ c u v (f (x + (2 : ℝ) • field 8 7 (field 8 7 x))) = -((4096 : ℂ) • f x) := by
  have e : ∀ x, fderiv ℝ f x (field 8 7 x) + (1 / 8 : ℂ) • (biv (lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) 8 7 + biv (lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) 8 7 + biv (lin (fam θ c)) 8 7) (f x) = μ • f x := fun x => by
    rw [generator_turn huv]; exact eigen x
  have h1 := ta_end_sq car c huv
  have h2 := ta_end car c (u := u) (v := v)
  have h3 := tb_end_sq car c huv
  have h4 := tb_end car c (u := u) (v := v)
  have h5 := end_sq car c
  have h6 := end_same car c
  have h7 := tab_end car c (u := u) (v := v)
  have h8 := tac_end car c (u := u) (v := v)
  have h9 := tbc_end car c (u := u) (v := v)
  unfold triple
  generalize lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) = a at *
  generalize lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) = b at *
  generalize lin (fam θ c) = d at *
  exact turned_families h1 h2 h3 h4 h5 h6 h7 h8 h9 hf hμ e x

theorem avg_twist (ω : ℝ) (T : Module.End ℂ F) {f : B → F} (hf : Continuous f) (hs : HasCompactSupport f) (s : Par act) (S : B → B) (h : ∀ x, T (f x) = -((4096 : ℂ) • f (S x))) (h6 : avg r c ω (fun x => f (S x)) s = avg r c ω f s) : T (avg r c ω f s) = -((4096 : ℂ) • avg r c ω f s) := by
  rw [← avg_linear r c ω _ hf hs s]
  simp only [h]
  have h7 : avg r c ω (fun x => -((4096 : ℂ) • f (S x))) s = -((4096 : ℂ) • avg r c ω (fun x => f (S x)) s) := by
    unfold avg
    rw [← integral_smul, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only [smul_neg, smul_comm (g ω z)])
  rw [h7, h6]

theorem killed (ω : ℝ) {f : B → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (kill : ∀ x, gen θ c i j f x = 0) (s : Par act) :
    (biv (lin (fam θ (c.succAbove 0))) i j + biv (lin (fam θ (c.succAbove 1))) i j + biv (lin (fam θ c)) i j) (avg r c ω f s) = 0 := by
  have h9 := avg_gen (θ := θ) r c ω hf hs hi hj s
  have h10 : avg r c ω (gen θ c i j f) s = 0 := by unfold avg; simp only [kill, smul_zero, integral_zero]
  rw [h10] at h9
  exact (smul_eq_zero.mp h9.symm).resolve_left (by norm_num)

include car sa in
theorem finish {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) {y : F} (h : ∀ i j : Fin 9, (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (5, 6), (2, 4), (1, 3), (4, 6)] → (biv (lin (fam θ (c.succAbove 0))) i j + biv (lin (fam θ (c.succAbove 1))) i j + biv (lin (fam θ c)) i j) y = 0)
    (hR : (triple θ c u v * halfAbout θ c u v) y = -((4096 : ℂ) • y)) : low θ c y = 0 := by
  have h1 := sq_fam car (c.succAbove 0)
  have h2 := sq_fam car (c.succAbove 1)
  have h3 := sq_fam car c
  have h4 := anti_same car (c.succAbove 0)
  have h5 := anti_same car (c.succAbove 1)
  have h6 := anti_same car c
  have h7 := anti_fam car (ne01 c)
  have h8 := anti_fam car (Fin.succAbove_ne c 0)
  have h9 := anti_fam car (Fin.succAbove_ne c 1)
  have ha := fam_symm sa (c.succAbove 0)
  have hb := fam_symm sa (c.succAbove 1)
  have hk := sgn_sq c
  unfold triple halfAbout at hR
  unfold low occ
  generalize fam θ (c.succAbove 0) = a at *
  generalize fam θ (c.succAbove 1) = b at *
  generalize fam θ c = d at *
  have k := odd_component_turned (c := d) hk h1 h2 h3 h4 h5 h6 h7 h8 h9 ha hb huv (y := y) h
  have z := k (by convert hR using 1)
  convert z using 1

/-- **A function of odd type has no component in the lowest level.**

`kill`: `J_{ij} f = 0` for five planes in the axes 0..6. `eigen`: `i J_{87} f = μ f` with `exp(πμ) = -1`. `sym`: `f` is invariant under the colour half-turns about the axes perpendicular to the frozen colour. `Γ` is their action on the coordinates. -/
theorem odd_average {f : B → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (ω : ℝ) {μ : ℂ} (hμ : Complex.exp (μ * Real.pi) = -1)
    (car : ∀ α β a b y, θ α a (θ β b y) + θ β b (θ α a y) = if α = β ∧ a = b then y else 0) (sa : ∀ α a x y, inner ℂ (θ α a x) y = inner ℂ x (θ α a y))
    (kill : ∀ i j : Fin 9, (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (5, 6), (2, 4), (1, 3), (4, 6)] → ∀ x, gen θ c i j f x = 0)
    (eigen : ∀ x, gen θ c 8 7 f x = μ • f x)
    (Γ : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → B ≃ₗᵢ[ℝ] B) (hΓ : ∀ u v h x k a, Γ u v h x (k, a) = ∑ b : Fin 3, turnMatrix (axis c u v) a b * x (k, b))
    (sym : ∀ u v h x, f (Γ u v h x) = halfAbout θ c u v (f x)) (flip : B ≃ₗᵢ[ℝ] B) (hflip : ∀ x k a, flip x (k, a) = sg k * x (k, a)) (s : Par act) : low θ c (avg r c ω f s) = 0 := by
  obtain ⟨u, v, huv, hp⟩ : ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ u * par s 0 + v * par s 1 = 0 := by
    by_cases h0 : par s 0 ^ 2 + par s 1 ^ 2 = 0
    · have h1 : par s 0 = 0 := by nlinarith [sq_nonneg (par s 0), sq_nonneg (par s 1)]
      exact ⟨1, 0, by norm_num, by rw [h1]; ring⟩
    · have hq := Real.sq_sqrt (add_nonneg (sq_nonneg (par s 0)) (sq_nonneg (par s 1)))
      have hn : √(par s 0 ^ 2 + par s 1 ^ 2) ≠ 0 := fun h => h0 (by rw [← hq, h]; ring)
      refine ⟨-par s 1 / √(par s 0 ^ 2 + par s 1 ^ 2), par s 0 / √(par s 0 ^ 2 + par s 1 ^ 2), ?_, by field_simp; ring⟩
      rw [div_pow, div_pow, hq, neg_sq, ← add_div, add_comm (par s 1 ^ 2), div_self h0]
  set y := avg r c ω f s with hy
  have turn : ∀ x, triple θ c u v (f (flip x)) = -((4096 : ℂ) • f x) := fun x => by
    have h3 : x + (2 : ℝ) • field 8 7 (field 8 7 x) = flip x := by
      apply PiLp.ext; rintro ⟨k, a⟩; rw [flip_eq, hflip]
    rw [← h3]; exact turned car c hf hμ eigen huv x
  let S : B ≃ₗᵢ[ℝ] B := (Γ u v huv).trans flip
  have hS : ∀ x k a, S x (k, a) = sg k * ∑ b : Fin 3, turnMatrix (axis c u v) a b * x (k, b) := fun x k a => (hflip _ k a).trans (congrArg (sg k * ·) (hΓ u v huv x k a))
  have hS2 : ∀ x, flip (S x) = Γ u v huv x := fun x => by
    apply PiLp.ext; rintro ⟨k, a⟩
    rw [hflip, show S x (k, a) = sg k * Γ u v huv x (k, a) from hflip _ k a, ← mul_assoc]
    have : sg k * sg k = 1 := by unfold sg; split_ifs <;> norm_num
    rw [this, one_mul]
  have both : ∀ x, (triple θ c u v * halfAbout θ c u v) (f x) = -((4096 : ℂ) • f (S x)) := fun x => by
    rw [Module.End.mul_apply, ← sym u v huv, ← hS2, turn]
  have hR : (triple θ c u v * halfAbout θ c u v) y = -((4096 : ℂ) • y) := by
    have h5 := combined r c s hp S hS
    have h6 := avg_isometry r c ω f S.toLinearIsometry s h5.1 h5.2
    rw [hy]; exact avg_twist r c ω _ hf.continuous hs s S both h6
  refine finish car sa c huv (fun i j hij => ?_) hR
  have h8 : i ≠ 8 ∧ j ≠ 8 := by clear * - hij; revert i j; decide
  exact killed r c ω hf hs h8.1 h8.2 (kill i j hij) s

omit [FiniteDimensional ℂ F] in
theorem avg_add (ω : ℝ) {φ ψ : B → F} (h : Continuous φ) (hs : HasCompactSupport φ) (k : Continuous ψ) (ks : HasCompactSupport ψ) (s : Par act) : avg r c ω (fun x => φ x + ψ x) s = avg r c ω φ s + avg r c ω ψ s := by
  unfold avg
  rw [← integral_add (avg_integrable r c ω h hs s) (avg_integrable r c ω k ks s)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => smul_add _ _ _)

omit [FiniteDimensional ℂ F] in
theorem avg_smul (ω : ℝ) (t : ℂ) (φ : B → F) (s : Par act) : avg r c ω (fun x => t • φ x) s = t • avg r c ω φ s := by
  unfold avg
  rw [← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => smul_comm (g ω z) t _)

omit [FiniteDimensional ℂ F] in
theorem low_add (y z : F) : low θ c (y + z) = low θ c y + low θ c z := map_add _ _ _

include car sa in
theorem low_smul (t : ℂ) (y : F) : low θ c (t • y) = t • low θ c y := low_comm car sa c (T := t • (1 : Module.End ℂ F)) (by rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]) y

#print axioms stable
#print axioms avg_gen
#print axioms odd_average
end
end FCP.OddAverage
