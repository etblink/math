import ShellResidual

/-! LOCAL CANDIDATE, not qualified. **The commutator of the fermion field with the multiplier, generic.**

`Y = μ Σ_{a,i} x_{ia} K_{ai}`, `K_{ai} = i Σ ε_{abc} γ^i_{αβ} θ_{αb} θ_{βc}`, and `S_s = Σ_{j,A,t} γ^j_{st} x_{jA} θ_{tA}` (the principal symbol). CAR gives
`[Y, S_s] = 2iμ Σ_{i,j,t,b,α} γ^j_{st} γ^i_{αt} (Σ_{a,A} ε_{abA} x_{ia} x_{jA}) θ_{αb}`.
The bracket is a component of `x_i × x_j`, of size at most `√(2V)`. That is all that is used: no Clifford relation and no sharp constant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.FieldCommutator
noncomputable section
open LineCalc PotentialCalc PairLevels Homogeneous ShellResidual Finset
open FCP.BFSSSU2 (epsilon3)
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-! ### The cross products. -/

/-- `Σ_{a,A} ε_{abA} u_a w_A`. -/
def cross (b : Fin 3) (u w : Fin 3 → ℝ) : ℝ := ∑ a, ∑ A, epsilon3 a b A * u a * w A

theorem lagrange (p q : Fin 9 → ℝ) (i j : Fin 9) : (p i * q j - q i * p j) ^ 2 ≤ 2 * ((∑ k, p k * p k) * (∑ k, q k * q k) - (∑ k, p k * q k) ^ 2) := by
  have h : ∑ i, ∑ j, (p i * q j - q i * p j) ^ 2 = 2 * ((∑ k, p k * p k) * (∑ k, q k * q k) - (∑ k, p k * q k) ^ 2) := by
    have e : ∀ i j, (p i * q j - q i * p j) ^ 2 = p i * p i * (q j * q j) + q i * q i * (p j * p j) - 2 * (p i * q i * (p j * q j)) := fun i j => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]; ring
  rw [← h]
  exact (single_le_sum (f := fun j => (p i * q j - q i * p j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, (p i * q j - q i * p j) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem cross_le (b : Fin 3) (x : B) (i j : Fin 9) : |cross b (fun a => x (i, a)) fun a => x (j, a)| ≤ 2 * Real.sqrt (V x) := by
  have hV := FCP.PhaseCalc.V_nonneg' x
  have m : ∀ a b, (∑ k, x (k, a) * x (k, b)) = M a b x := fun _ _ => rfl
  have g : ∀ a b, 0 ≤ M a a x * M b b x - M a b x ^ 2 := fun a b => by
    have h := (sq_nonneg _).trans (lagrange (fun k => x (k, a)) (fun k => x (k, b)) 0 0)
    simp only [m] at h; linarith
  have l : ∀ a b, (x (i, a) * x (j, b) - x (i, b) * x (j, a)) ^ 2 ≤ 2 * (M a a x * M b b x - M a b x ^ 2) := fun a b => lagrange (fun k => x (k, a)) (fun k => x (k, b)) i j
  refine Real.abs_le_sqrt (y := 4 * V x) ?_ |>.trans (le_of_eq ?_)
  · have g01 := g 0 1; have g02 := g 0 2; have g12 := g 1 2
    unfold V
    fin_cases b
    · have := l 1 2; simp only [cross, Fin.sum_univ_three, epsilon3]; simp; nlinarith
    · have := l 0 2; simp only [cross, Fin.sum_univ_three, epsilon3]; simp; nlinarith
    · have := l 0 1; simp only [cross, Fin.sum_univ_three, epsilon3]; simp; nlinarith
  · rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### The commutator in an algebra. -/
section Algebra
variable {R : Type*} [Ring R] [Algebra ℂ R] {θ : Fin 16 → Fin 3 → R}

/-- `K_{ai}`. -/
def Kop (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (θ : Fin 16 → Fin 3 → R) (a : Fin 3) (i : Fin 9) : R :=
  ∑ b, ∑ c, ∑ α, ∑ β, ((epsilon3 a b c : ℂ) * (γ i α β : ℂ) * Complex.I) • (θ α b * θ β c)

theorem pair_bracket (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) (α β t : Fin 16) (b c A : Fin 3) :
    θ α b * θ β c * θ t A - θ t A * (θ α b * θ β c) = (if (β, c) = (t, A) then (1 : ℂ) else 0) • θ α b - (if (α, b) = (t, A) then (1 : ℂ) else 0) • θ β c := by
  have h1 := car β t c A
  have h2 := car α t b A
  have e : θ α b * θ β c * θ t A - θ t A * (θ α b * θ β c) = θ α b * (θ β c * θ t A + θ t A * θ β c) - (θ α b * θ t A + θ t A * θ α b) * θ β c := by noncomm_ring
  rw [e, h1, h2]; split_ifs <;> simp

theorem eps_swap (a b c : Fin 3) : epsilon3 a c b = -epsilon3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [epsilon3]

theorem K_bracket (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} (sym : ∀ i a b, γ i a b = γ i b a)
    (a : Fin 3) (i : Fin 9) (t : Fin 16) (A : Fin 3) : Kop γ θ a i * θ t A - θ t A * Kop γ θ a i = ∑ b, ∑ α, (2 * Complex.I * (epsilon3 a b A : ℂ) * (γ i α t : ℂ)) • θ α b := by
  have h1 : Kop γ θ a i * θ t A - θ t A * Kop γ θ a i = ∑ b, ∑ c, ∑ α, ∑ β, ((epsilon3 a b c : ℂ) * (γ i α β : ℂ) * Complex.I) • ((if (β, c) = (t, A) then (1 : ℂ) else 0) • θ α b - (if (α, b) = (t, A) then (1 : ℂ) else 0) • θ β c) := by
    simp only [Kop, sum_mul, mul_sum, ← sum_sub_distrib, ← pair_bracket car, smul_sub, smul_mul_assoc, mul_smul_comm]
  have p1 : ∑ b, ∑ c, ∑ α, ∑ β, ((epsilon3 a b c : ℂ) * (γ i α β : ℂ) * Complex.I) • ((if (β, c) = (t, A) then (1 : ℂ) else 0) • θ α b) = ∑ b, ∑ α, ((epsilon3 a b A : ℂ) * (γ i α t : ℂ) * Complex.I) • θ α b := by
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single A (fun c _ hc => sum_eq_zero fun α _ => sum_eq_zero fun β _ => by rw [ite_eq_right fun e => hc (congrArg Prod.snd e), zero_smul, smul_zero]) fun h => absurd (mem_univ _) h]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_eq_single t (fun β _ hβ => by rw [ite_eq_right fun e => hβ (congrArg Prod.fst e), zero_smul, smul_zero]) fun h => absurd (mem_univ _) h, ite_eq_left rfl, one_smul]
  have p2 : ∑ b, ∑ c, ∑ α, ∑ β, ((epsilon3 a b c : ℂ) * (γ i α β : ℂ) * Complex.I) • ((if (α, b) = (t, A) then (1 : ℂ) else 0) • θ β c) = ∑ c, ∑ β, ((epsilon3 a A c : ℂ) * (γ i t β : ℂ) * Complex.I) • θ β c := by
    rw [sum_eq_single A (fun b _ hb => sum_eq_zero fun c _ => sum_eq_zero fun α _ => sum_eq_zero fun β _ => by rw [ite_eq_right fun e => hb (congrArg Prod.snd e), zero_smul, smul_zero]) fun h => absurd (mem_univ _) h]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single t (fun α _ hα => sum_eq_zero fun β _ => by rw [ite_eq_right fun e => hα (congrArg Prod.fst e), zero_smul, smul_zero]) fun h => absurd (mem_univ _) h]
    exact sum_congr rfl fun β _ => by rw [ite_eq_left rfl, one_smul]
  rw [h1]
  simp only [smul_sub, sum_sub_distrib]
  rw [p1, p2, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [← sub_smul, eps_swap a b A, sym i t α]; congr 1; push_cast; ring

/-- The field, and the symbol. -/
def Yop (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (θ : Fin 16 → Fin 3 → R) (x : B) : R := ∑ a, ∑ i, ((μ * x (i, a) : ℝ) : ℂ) • Kop γ θ a i
def Sop (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (θ : Fin 16 → Fin 3 → R) (s : Fin 16) (x : B) : R := ∑ j, ∑ A, ∑ t, ((γ j s t * x (j, A) : ℝ) : ℂ) • θ t A

theorem reorder {V : Type*} [AddCommMonoid V] (F : Fin 3 → Fin 9 → Fin 9 → Fin 3 → Fin 16 → Fin 3 → Fin 16 → V) :
    ∑ a, ∑ i, ∑ j, ∑ A, ∑ t, ∑ b, ∑ α, F a i j A t b α = ∑ i, ∑ j, ∑ t, ∑ b, ∑ α, ∑ a, ∑ A, F a i j A t b α := by
  have h1 : ∑ a, ∑ i, ∑ j, ∑ A, ∑ t, ∑ b, ∑ α, F a i j A t b α = ∑ p : Fin 3 × Fin 9 × Fin 9 × Fin 3 × Fin 16 × Fin 3 × Fin 16, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ i, ∑ j, ∑ t, ∑ b, ∑ α, ∑ a, ∑ A, F a i j A t b α = ∑ p : Fin 9 × Fin 9 × Fin 16 × Fin 3 × Fin 16 × Fin 3 × Fin 3, F p.2.2.2.2.2.1 p.1 p.2.1 p.2.2.2.2.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1, p.2.2.2.1)
      invFun := fun p => (p.2.2.2.2.2.1, p.1, p.2.1, p.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- The commutator, and its linearity in finite sums. -/
def br (T U : R) : R := T * U - U * T
theorem br_sum_left {ι : Type*} (I : Finset ι) (T : ι → R) (U : R) : br (∑ i ∈ I, T i) U = ∑ i ∈ I, br (T i) U := by unfold br; rw [sum_mul, mul_sum, sum_sub_distrib]
theorem br_sum_right {ι : Type*} (I : Finset ι) (T : R) (U : ι → R) : br T (∑ i ∈ I, U i) = ∑ i ∈ I, br T (U i) := by unfold br; rw [sum_mul, mul_sum, sum_sub_distrib]
theorem br_smul_left (c : ℂ) (T U : R) : br (c • T) U = c • br T U := by unfold br; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem br_smul_right (c : ℂ) (T U : R) : br T (c • U) = c • br T U := by unfold br; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem br_mul (T U W : R) : br T (U * W) = br T U * W + U * br T W := by unfold br; noncomm_ring

set_option maxHeartbeats 800000 in
/-- **The commutator identity.** -/
theorem field_bracket (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} (sym : ∀ i a b, γ i a b = γ i b a) (s : Fin 16) (x : B) :
    br (Yop γ θ x) (Sop γ θ s x) =
      ∑ i, ∑ j, ∑ t, ∑ b, ∑ α, (2 * Complex.I * ((μ * γ j s t * γ i α t * cross b (fun a => x (i, a)) fun a => x (j, a) : ℝ) : ℂ)) • θ α b := by
  have h1 : br (Yop γ θ x) (Sop γ θ s x) = ∑ a, ∑ i, ∑ j, ∑ A, ∑ t, (((μ * x (i, a) : ℝ) : ℂ) * ((γ j s t * x (j, A) : ℝ) : ℂ)) • br (Kop γ θ a i) (θ t A) := by
    unfold Yop
    simp only [br_sum_left, br_smul_left]
    unfold Sop
    simp only [br_sum_right, br_smul_right, smul_sum, smul_smul]
  rw [h1]
  have hK : ∀ a i t A, br (Kop γ θ a i) (θ t A) = _ := K_bracket car sym
  simp only [hK, smul_sum, smul_smul]
  rw [reorder]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ => sum_congr rfl fun b _ => sum_congr rfl fun α _ => ?_
  simp only [← sum_smul]
  congr 1
  unfold cross
  push_cast
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun A _ => by ring
end Algebra

/-! ### Norms. -/
section Norms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {θ : Fin 16 → Fin 3 → E →L[ℂ] E} {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ}

/-- `9 · 9 · 16 · 3 · 16` terms, each at most `4 √V`. -/
def N₁ : ℝ := 248832

theorem bracket_norm (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) (sym : ∀ i a b, γ i a b = γ i b a) (hγ : ∀ i a b, |γ i a b| ≤ 1) (hθ : ∀ s a v, ‖θ s a v‖ ≤ ‖v‖)
    (s : Fin 16) (x : B) (v : E) : ‖br (Yop γ θ x) (Sop γ θ s x) v‖ ≤ N₁ * Real.sqrt (V x) * ‖v‖ := by
  rw [field_bracket car sym]
  simp only [_root_.sum_apply, _root_.smul_apply]
  have term : ∀ i j t b α, ‖(2 * Complex.I * ((μ * γ j s t * γ i α t * cross b (fun a => x (i, a)) fun a => x (j, a) : ℝ) : ℂ)) • θ α b v‖ ≤ 4 * Real.sqrt (V x) * ‖v‖ := fun i j t b α => by
    rw [norm_smul]
    refine mul_le_mul ?_ (hθ α b v) (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos μ_pos]
    have h0 := cross_le b x i j
    have h1 : μ * |γ j s t| * |γ i α t| ≤ 1 := by
      have a1 := hγ j s t; have a2 := hγ i α t; have a3 := FCP.PointEstimate.μ_le
      have p := μ_pos
      calc μ * |γ j s t| * |γ i α t| ≤ 1 * 1 * 1 := by gcongr; linarith
        _ = 1 := by norm_num
    calc ‖(2 : ℂ)‖ * 1 * (μ * |γ j s t| * |γ i α t| * _) ≤ 2 * 1 * (1 * (2 * Real.sqrt (V x))) := by
          rw [show ‖(2 : ℂ)‖ = 2 by simp]; gcongr
      _ = _ := by ring
  have key : ∀ {ι : Type} [Fintype ι] (F : ι → E) (c : ℝ), (∀ i, ‖F i‖ ≤ c) → ‖∑ i, F i‖ ≤ (Fintype.card ι : ℝ) * c := fun F c hF => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hF i).trans (le_of_eq ?_)); rw [sum_const, card_univ, nsmul_eq_mul]
  refine (key _ _ fun i => key _ _ fun j => key _ _ fun t => key _ _ fun b => key _ _ fun α => term i j t b α).trans (le_of_eq ?_)
  simp only [Fintype.card_fin]; unfold N₁; push_cast; ring

theorem symbol_norm (hγ : ∀ i a b, |γ i a b| ≤ 1) (hθ : ∀ s a v, ‖θ s a v‖ ≤ ‖v‖) (s : Fin 16) (x : B) (v : E) : ‖Sop γ θ s x v‖ ≤ 432 * ‖x‖ * ‖v‖ := by
  unfold Sop
  simp only [_root_.sum_apply, _root_.smul_apply]
  have term : ∀ j A t, ‖((γ j s t * x (j, A) : ℝ) : ℂ) • θ t A v‖ ≤ ‖x‖ * ‖v‖ := fun j A t => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hθ t A v) (norm_nonneg _) (norm_nonneg _)
    calc |γ j s t| * |x (j, A)| ≤ 1 * ‖x‖ := mul_le_mul (hγ _ _ _) (FCP.FilterCalc.coord_le x (j, A)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have key : ∀ {ι : Type} [Fintype ι] (F : ι → E) (c : ℝ), (∀ i, ‖F i‖ ≤ c) → ‖∑ i, F i‖ ≤ (Fintype.card ι : ℝ) * c := fun F c hF => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hF i).trans (le_of_eq ?_)); rw [sum_const, card_univ, nsmul_eq_mul]
  refine (key _ _ fun j => key _ _ fun A => key _ _ fun t => term j A t).trans (le_of_eq ?_)
  simp only [Fintype.card_fin]; push_cast; ring

theorem pair_norm (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) (sym : ∀ i a b, γ i a b = γ i b a) (hγ : ∀ i a b, |γ i a b| ≤ 1) (hθ : ∀ s a v, ‖θ s a v‖ ≤ ‖v‖)
    (a b : Fin 16) (x : B) (v : E) : ‖br (Yop γ θ x) (Sop γ θ a x * Sop γ θ b x) v‖ ≤ 864 * N₁ * ‖x‖ * Real.sqrt (V x) * ‖v‖ := by
  have hN : (0 : ℝ) ≤ N₁ := by unfold N₁; norm_num
  rw [br_mul, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  have b1 := (bracket_norm car sym hγ hθ a x (Sop γ θ b x v)).trans (mul_le_mul_of_nonneg_left (symbol_norm hγ hθ b x v) (mul_nonneg hN (Real.sqrt_nonneg _)))
  have b2 := (symbol_norm hγ hθ a x (br (Yop γ θ x) (Sop γ θ b x) v)).trans (mul_le_mul_of_nonneg_left (bracket_norm car sym hγ hθ b x v) (mul_nonneg (by norm_num) (norm_nonneg x)))
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_)); ring

/-! ### The family `Σ p_ab S_a S_b`. -/

def Aop (p : Fin 16 → Fin 16 → B → ℂ) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (θ : Fin 16 → Fin 3 → E →L[ℂ] E) (x : B) : E →L[ℂ] E := ∑ a, ∑ b, p a b x • (Sop γ θ a x * Sop γ θ b x)

theorem symbol_smooth (s : Fin 16) : ContDiff ℝ (⊤ : ℕ∞) (Sop γ θ s) := by
  unfold Sop
  refine ContDiff.sum fun j _ => ContDiff.sum fun A _ => ContDiff.sum fun t _ => ?_
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : B => x (j, A)))).smul contDiff_const

theorem symbol_scale (s : Fin 16) (t : ℝ) (x : B) : Sop γ θ s (t • x) = (t : ℂ) • Sop γ θ s x := by
  unfold Sop
  simp only [smul_sum, smul_smul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun A _ => sum_congr rfl fun r _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul]; congr 1; push_cast; ring

theorem double_bound {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℂ W] {c : ι → ι → ℂ} {w : ι → ι → W} {C : ι → ι → ℝ} {r q : ℝ} (c0 : ∀ a b, 0 ≤ C a b) (hr : 0 ≤ r)
    (hc : ∀ a b, ‖c a b‖ ≤ C a b * r) (hw : ∀ a b, ‖w a b‖ ≤ q) : ‖∑ a, ∑ b, c a b • w a b‖ ≤ (∑ a, ∑ b, C a b) * (r * q) := by
  have each : ∀ a b, ‖c a b • w a b‖ ≤ C a b * (r * q) := fun a b => by
    rw [norm_smul, ← mul_assoc]; exact mul_le_mul (hc a b) (hw a b) (norm_nonneg _) (mul_nonneg (c0 a b) hr)
  calc _ ≤ ∑ a, ∑ b, C a b * (r * q) := (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => each a b))
    _ = _ := by simp only [← sum_mul]

theorem family_smooth {p : Fin 16 → Fin 16 → B → ℂ} (ps : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (p a b)) : ContDiff ℝ (⊤ : ℕ∞) (Aop p γ θ) := by
  unfold Aop
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => (ps a b).smul ((symbol_smooth a).mul (symbol_smooth b))

theorem family_scale {p : Fin 16 → Fin 16 → B → ℂ} {d : ℕ} (ph : ∀ a b, Hom d (p a b)) {t : ℝ} (ht : 0 < t) (x : B) : Aop p γ θ (t • x) = ((t ^ (d + 2) : ℝ) : ℂ) • Aop p γ θ x := by
  unfold Aop
  simp only [smul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [ph a b t ht x, symbol_scale, symbol_scale, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [← Complex.coe_smul, smul_eq_mul]; push_cast; ring

theorem family_bracket (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) (sym : ∀ i a b, γ i a b = γ i b a) (hγ : ∀ i a b, |γ i a b| ≤ 1) (hθ : ∀ s a v, ‖θ s a v‖ ≤ ‖v‖)
    {p : Fin 16 → Fin 16 → B → ℂ} {d : ℕ} {C : Fin 16 → Fin 16 → ℝ} (c0 : ∀ a b, 0 ≤ C a b) {x : B} (cb : ∀ a b, ‖p a b x‖ ≤ C a b * ‖x‖ ^ d) (v : E) :
    ‖br (Yop γ θ x) (Aop p γ θ x) v‖ ≤ (∑ a, ∑ b, C a b) * (864 * N₁) * ‖x‖ ^ (d + 1) * Real.sqrt (V x) * ‖v‖ := by
  have e : br (Yop γ θ x) (Aop p γ θ x) v = ∑ a, ∑ b, p a b x • br (Yop γ θ x) (Sop γ θ a x * Sop γ θ b x) v := by
    unfold Aop
    simp only [br_sum_right, br_smul_right, _root_.sum_apply, _root_.smul_apply]
  rw [e]
  refine (double_bound c0 (pow_nonneg (norm_nonneg x) d) cb fun a b => pair_norm car sym hγ hθ a b x v).trans (le_of_eq ?_)
  ring

/-- The family on the underlying real space. -/
def Areal (p : Fin 16 → Fin 16 → B → ℂ) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (θ : Fin 16 → Fin 3 → E →L[ℂ] E) (x : B) : E →L[ℝ] E := (Aop p γ θ x).restrictScalars ℝ
theorem Areal_apply (p : Fin 16 → Fin 16 → B → ℂ) (x : B) (v : E) : Areal p γ θ x v = Aop p γ θ x v := rfl
theorem br_apply (T U : E →L[ℂ] E) (v : E) : br T U v = T (U v) - U (T v) := rfl

/-- **The family has the properties needed for the residual.** -/
theorem family (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) (sym : ∀ i a b, γ i a b = γ i b a) (hγ : ∀ i a b, |γ i a b| ≤ 1) (hθ : ∀ s a v, ‖θ s a v‖ ≤ ‖v‖)
    {f : B → E →L[ℝ] E} (hf : ∀ x v, f x v = Yop γ θ x v) {p : Fin 16 → Fin 16 → B → ℂ} {d : ℕ} (ps : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (p a b)) (ph : ∀ a b, Hom d (p a b)) :
    ∃ N : ℝ, Family f (Areal p γ θ) d N := by
  choose C c0 cb using fun a b => (ph a b).bound (ps a b).continuous
  have hC : 0 ≤ ∑ a, ∑ b, C a b := sum_nonneg fun a _ => sum_nonneg fun b _ => c0 a b
  have hN : (0 : ℝ) ≤ N₁ := by unfold N₁; norm_num
  refine ⟨(∑ a, ∑ b, C a b) * (864 * N₁), (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.comp (family_smooth ps), fun t ht x => ?_, mul_nonneg hC (mul_nonneg (by norm_num) hN), fun x hx v => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [_root_.smul_apply, Areal_apply, Areal_apply, family_scale ph ht, _root_.smul_apply, Complex.coe_smul]
  · rw [hf, hf, Areal_apply, Areal_apply, ← br_apply]
    exact family_bracket car sym hγ hθ c0 (fun a b => cb a b x hx) v
end Norms

#print axioms field_bracket
#print axioms bracket_norm
#print axioms family
end
end FCP.FieldCommutator
