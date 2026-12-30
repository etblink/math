import ColourSpin

/-! LOCAL CANDIDATE, not qualified. Casimir identity, covariance, double commutators and the Ward decomposition, in any complex algebra
with 48 normalized Majorana elements `θ (α,a)`, `θ_x θ_y + θ_y θ_x = δ_xy`. The gamma matrices are the
literal ones (`ColourSpin.eps_gamma`). See `ColourSpin` for the conventions. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.CasimirAlgebra
noncomputable section
open Finset Matrix FCP.CarBilinear FCP.ColourSpin FCP.GammaFierz
open FCP.ChargeProjectors (e1 e2)
open scoped Kronecker

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `X M = i θᵀ M θ`. -/
def X (θ : Idx → A) (M : Matrix Idx Idx ℂ) : A := Complex.I • D θ M
def K (θ : Idx → A) (p : Fin 9 × Fin 3) : A := X θ (Mk p)
def C (θ : Idx → A) (a : Fin 3) : A := X θ (Mc a)
/-- The rotation generator; zero for equal labels. -/
def S (θ : Idx → A) (i j : Fin 9) : A := if i = j then 0 else X θ (Ms i j)

section
variable (θ : Idx → A)
theorem X_smul (c : ℂ) (M) : X θ (c • M) = c • X θ M := by unfold X; rw [D_smul, smul_comm]
theorem X_sub (M N) : X θ (M - N) = X θ M - X θ N := by unfold X; rw [D_sub, smul_sub]
theorem X_add (M N) : X θ (M + N) = X θ M + X θ N := by unfold X; rw [D_add, smul_add]
theorem X_zero : X θ 0 = 0 := by unfold X; rw [D_zero, smul_zero]
theorem X_sum {κ : Type*} (t : Finset κ) (M : κ → Matrix Idx Idx ℂ) : X θ (∑ p ∈ t, M p) = ∑ p ∈ t, X θ (M p) := by
  unfold X; rw [D_sum, smul_sum]
theorem D_X (M) : D θ M = -(Complex.I • X θ M) := by unfold X; rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
theorem X_sq (M) : X θ M * X θ M = -(Q θ fun i j k l => M i j * M k l) := by
  unfold X; rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, D_mul]
end

/-! ### The coefficient tensor of the Casimir combination -/

def dl (a b : Fin 3) : ℂ := if a = b then 1 else 0
theorem dl_comm (a b : Fin 3) : dl a b = dl b a := by unfold dl; simp only [eq_comm]

/-- `Σ M_p ⊗ M_p` over the three families, with weights `1, 3, 1`. -/
def W (x y z w : Idx) : ℂ :=
  (P x.1 y.1 z.1 w.1 : ℂ) * (dl x.2 z.2 * dl y.2 w.2 - dl x.2 w.2 * dl y.2 z.2) + (R x.1 y.1 z.1 w.1 : ℂ) * (dl x.2 y.2 * dl z.2 w.2)

theorem e1_symm : ∀ i a b, e1 i b a = e1 i a b := by decide +kernel
theorem e2_skew : ∀ i j a b, i < j → e2 i j b a = -e2 i j a b := by decide +kernel

theorem P_left (α β γ δ) : P β α γ δ = P α β γ δ := by unfold P; simp_rw [e1_symm _ α β, eq_comm (a := β)]
theorem P_right (α β γ δ) : P α β δ γ = P α β γ δ := by unfold P; simp_rw [e1_symm _ γ δ, eq_comm (a := δ)]
theorem P_swap (α β γ δ) : P γ δ α β = P α β γ δ := by
  unfold P; congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · ring
theorem R_left (α β γ δ) : R β α γ δ = -R α β γ δ := by
  unfold R; simp only [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [e2_skew i j α β h]; ring
  · rfl
theorem R_swap (α β γ δ) : R γ δ α β = R α β γ δ := by
  unfold R; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem W_skew (x y z w : Idx) : W x y z w = -W y x z w := by
  unfold W; rw [P_left, R_left, dl_comm y.2 x.2]; push_cast; ring
theorem W_pair (x y z w : Idx) : W x y z w = W z w x y := by
  unfold W; rw [P_swap, R_swap, dl_comm z.2 x.2, dl_comm w.2 y.2, dl_comm z.2 y.2, dl_comm w.2 x.2]; ring

/-- **The cyclic identity**, from the Fierz identity. -/
theorem W_cyc (x y z w : Idx) : W x y z w + W y z x w + W z x y w = 0 := by
  obtain ⟨α, a⟩ := x; obtain ⟨β, b⟩ := y; obtain ⟨γ, c⟩ := z; obtain ⟨δ, d⟩ := w
  unfold W
  change (P α β γ δ : ℂ) * (dl a c * dl b d - dl a d * dl b c) + (R α β γ δ : ℂ) * (dl a b * dl c d) +
    ((P β γ α δ : ℂ) * (dl b a * dl c d - dl b d * dl c a) + (R β γ α δ : ℂ) * (dl b c * dl a d)) +
    ((P γ α β δ : ℂ) * (dl c b * dl a d - dl c d * dl a b) + (R γ α β δ : ℂ) * (dl c a * dl b d)) = 0
  rw [fierz α β γ δ, fierz β γ α δ, fierz γ α β δ]
  have t1 : P β γ α δ = P α δ β γ := P_swap _ _ _ _
  have t2 : P γ α β δ = P α γ β δ := P_left _ _ _ _
  have t3 : P β δ α γ = P α γ β δ := P_swap _ _ _ _
  have t4 : P β α γ δ = P α β γ δ := P_left _ _ _ _
  have t5 : P β δ γ α = P α γ β δ := (P_right _ _ _ _).trans t3
  have t6 : P γ β α δ = P α δ β γ := (P_left _ _ _ _).trans t1
  have t7 : P γ δ α β = P α β γ δ := P_swap _ _ _ _
  simp only [t1, t2, t4, t5, t6, t7, dl_comm b a, dl_comm c a, dl_comm c b]
  push_cast; ring

theorem W_trace : ∑ x : Idx, ∑ y : Idx, W x y y x = -2880 := by
  have h1 : ∑ a : Fin 3, ∑ b : Fin 3, (dl a b * dl b a - dl a a * dl b b) = -6 := by
    unfold dl; simp; norm_num
  have h2 : ∑ a : Fin 3, ∑ b : Fin 3, dl a b * dl b a = 3 := by unfold dl; simp
  have h : ∑ x : Idx, ∑ y : Idx, W x y y x = ∑ α, ∑ β, ((P α β β α : ℂ) * (-6) + (R α β β α : ℂ) * 3) := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun β _ => ?_
    unfold W
    simp only [sum_add_distrib, ← mul_sum]
    rw [h1, h2]
  have p := congrArg (Int.cast : ℤ → ℂ) P_trace
  have r := congrArg (Int.cast : ℤ → ℂ) R_trace
  push_cast at p r
  rw [h]; simp only [sum_add_distrib, ← sum_mul]; rw [p, r]; norm_num

variable {θ : Idx → A}

theorem W_families (x y z w : Idx) : W x y z w = ∑ p, Mk p x y * Mk p z w + 3 * ∑ a, Mc a x y * Mc a z w
    + ∑ i : Fin 9, ∑ j : Fin 9, if i < j then Ms i j x y * Ms i j z w else 0 := by
  obtain ⟨α, a⟩ := x; obtain ⟨β, b⟩ := y; obtain ⟨γ, c⟩ := z; obtain ⟨δ, d⟩ := w
  have e := congrArg (Int.cast : ℤ → ℂ) (eps_pair a b c d)
  push_cast at e
  have hE : ∑ r, E r a b * E r c d = dl a c * dl b d - dl a d * dl b c := by unfold E dl; exact e
  have h1 : ∑ p, Mk p (α, a) (β, b) * Mk p (γ, c) (δ, d) = (∑ i, G i α β * G i γ δ) * ∑ r, E r a b * E r c d := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
    simp only [Mk, kroneckerMap_apply]; ring
  have h2 : ∑ r, Mc r (α, a) (β, b) * Mc r (γ, c) (δ, d) = ((if α = β then 1 else 0) * (if γ = δ then 1 else 0)) * ∑ r, E r a b * E r c d := by
    rw [mul_sum]; refine sum_congr rfl fun r _ => ?_
    simp only [Mc, kroneckerMap_apply, Matrix.one_apply]; ring
  have h3 : (∑ i : Fin 9, ∑ j : Fin 9, if i < j then Ms i j (α, a) (β, b) * Ms i j (γ, c) (δ, d) else 0) = (R α β γ δ : ℂ) * (dl a b * dl c d) := by
    unfold R; push_cast; rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Ms, kroneckerMap_apply, Matrix.one_apply, G_two, dl]; ring
    · rw [zero_mul]
  rw [h1, h2, h3, hE]
  unfold W P G; push_cast; ring

/-- **The Casimir identity** `Σ K² + 3 Σ C² + Σ_{i<j} S² = 1440`. -/
theorem casimir (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) :
    ∑ p, K θ p * K θ p + (3 : ℂ) • ∑ a, C θ a * C θ a + ∑ i : Fin 9, ∑ j : Fin 9, (if i < j then S θ i j * S θ i j else 0) = (1440 : ℂ) • (1 : A) := by
  have q := quartic car W_skew W_pair W_cyc
  rw [W_trace] at q
  have hS (i j : Fin 9) : (if i < j then S θ i j * S θ i j else 0) = -(Q θ fun x y z w => if i < j then Ms i j x y * Ms i j z w else 0) := by
    split_ifs with h
    · unfold S; rw [ite_eq_right (ne_of_lt h), X_sq]
    · simp [Q]
  have hW : Q θ W = ∑ p, (Q θ fun x y z w => Mk p x y * Mk p z w) + (3 : ℂ) • ∑ a, (Q θ fun x y z w => Mc a x y * Mc a z w)
      + ∑ i : Fin 9, ∑ j : Fin 9, Q θ fun x y z w => if i < j then Ms i j x y * Ms i j z w else 0 := by
    have : W = fun x y z w => (∑ p, Mk p x y * Mk p z w + 3 * ∑ a, Mc a x y * Mc a z w)
      + ∑ i : Fin 9, ∑ j : Fin 9, if i < j then Ms i j x y * Ms i j z w else 0 := by
      funext x y z w; exact W_families x y z w
    rw [this, Q_add, Q_add, Q_smul, Q_sum, Q_sum, Q_sum]
    congr 1; exact sum_congr rfl fun i _ => by rw [Q_sum]
  simp only [hS, K, C, X_sq, sum_neg_distrib, smul_neg]
  rw [← neg_add, ← neg_add, ← hW, q, ← neg_smul]; norm_num

/-! ### Commutators -/
section Comm
variable (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0)
include car

/-- `[X M, X N] = 2i X [M, N]`. -/
theorem X_bracket {M N : Matrix Idx Idx ℂ} (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    X θ M * X θ N - X θ N * X θ M = (2 * Complex.I) • X θ (M * N - N * M) := by
  unfold X
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, bracket car hM hN, smul_smul, smul_smul]
  congr 1; ring

theorem GGG (i j k : Fin 9) (hij : i ≠ j) : G i * G j * G k - G k * (G i * G j) =
    (if j = k then 2 else 0 : ℂ) • G i - (if i = k then 2 else 0 : ℂ) • G j := by
  by_cases hj : j = k
  · subst hj
    rw [ite_eq_left rfl, ite_eq_right hij, zero_smul, sub_zero, Matrix.mul_assoc, G_sq, Matrix.mul_one, ← Matrix.mul_assoc, G_conj, ite_eq_right hij.symm]
    module
  · by_cases hi : i = k
    · subst hi
      rw [ite_eq_right hj, ite_eq_left rfl, zero_smul, zero_sub, G_conj, ite_eq_right hij, ← Matrix.mul_assoc, G_sq, Matrix.one_mul]
      module
    · rw [ite_eq_right hj, ite_eq_right hi, zero_smul, zero_smul, sub_zero, Matrix.mul_assoc, G_anti hj, Matrix.mul_neg, ← Matrix.mul_assoc, G_anti hi,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc, sub_self]

/-- **Rotation covariance of `K`**: `[S_ij, K_ka] = 4i (δ_jk K_ia - δ_ik K_ja)`. -/
theorem S_K {i j : Fin 9} (hij : i ≠ j) (k : Fin 9) (a : Fin 3) : S θ i j * K θ (k, a) - K θ (k, a) * S θ i j =
    (4 * Complex.I) • ((if j = k then K θ (i, a) else 0) - (if i = k then K θ (j, a) else 0)) := by
  unfold S K
  rw [ite_eq_right hij, X_bracket car (Ms_skew hij) (Mk_skew _)]
  have h : Ms i j * Mk (k, a) - Mk (k, a) * Ms i j = (if j = k then 2 else 0 : ℂ) • Mk (i, a) - (if i = k then 2 else 0 : ℂ) • Mk (j, a) := by
    unfold Ms Mk
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← smul_kronecker, ← smul_kronecker]
    have s (P Q : Matrix (Fin 16) (Fin 16) ℂ) (F : Matrix (Fin 3) (Fin 3) ℂ) : P ⊗ₖ F - Q ⊗ₖ F = (P - Q) ⊗ₖ F := by
      ext x y; simp [kroneckerMap_apply, sub_mul]
    rw [s, s, GGG car i j k hij]
  rw [h, X_sub, X_smul, X_smul, smul_sub, smul_sub, smul_smul, smul_smul]
  split_ifs <;> module

/-- `[E_a, E_b] = -Σ_c ε_abc E_c`. -/
theorem EE (a b : Fin 3) : E a * E b - E b * E a = -∑ c, (eps a b c : ℂ) • E c := by
  have h : ∀ a b x y, (∑ r, eps a x r * eps b r y) - (∑ r, eps b x r * eps a r y) = -∑ c, eps a b c * eps c x y := by decide
  ext x y
  rw [Matrix.sub_apply, E_mul_apply, E_mul_apply, ← Int.cast_sub, h, Matrix.neg_apply, Matrix.sum_apply]
  push_cast; rfl

/-- **Colour covariance of `K`**: `[C_a, K_ib] = -2i Σ_c ε_abc K_ic`. -/
theorem C_K (a : Fin 3) (i : Fin 9) (b : Fin 3) : C θ a * K θ (i, b) - K θ (i, b) * C θ a =
    (-2 * Complex.I) • ∑ c, (eps a b c : ℂ) • K θ (i, c) := by
  unfold C K
  rw [X_bracket car (Mc_skew a) (Mk_skew _)]
  have h : Mc a * Mk (i, b) - Mk (i, b) * Mc a = (-1 : ℂ) • ∑ c, (eps a b c : ℂ) • Mk (i, c) := by
    unfold Mc Mk
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have s (F F' : Matrix (Fin 3) (Fin 3) ℂ) : G i ⊗ₖ F - G i ⊗ₖ F' = G i ⊗ₖ (F - F') := by
      ext x y; simp [kroneckerMap_apply, mul_sub]
    rw [s, EE car]
    ext x y
    simp only [kroneckerMap_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_neg, mul_sum, neg_one_mul]; congr 1
    exact sum_congr rfl fun c _ => by ring
  rw [h, X_smul, X_sum, smul_smul]
  simp only [X_smul]
  congr 1; ring

/-- `Σ_p [K_p, [K_p, K_q]] = 200 K_q`. -/
theorem double_K (q : Fin 9 × Fin 3) : ∑ p, (K θ p * (K θ p * K θ q - K θ q * K θ p) - (K θ p * K θ q - K θ q * K θ p) * K θ p) = (200 : ℂ) • K θ q := by
  have sk (p) : (Mk p * Mk q - Mk q * Mk p)ᵀ = -(Mk p * Mk q - Mk q * Mk p) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Mk_skew, Mk_skew]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  have h (p) : K θ p * (K θ p * K θ q - K θ q * K θ p) - (K θ p * K θ q - K θ q * K θ p) * K θ p =
      (-4 : ℂ) • X θ (Mk p * (Mk p * Mk q - Mk q * Mk p) - (Mk p * Mk q - Mk q * Mk p) * Mk p) := by
    unfold K
    rw [X_bracket car (Mk_skew p) (Mk_skew q), mul_smul_comm, smul_mul_assoc, ← smul_sub, X_bracket car (Mk_skew p) (sk p), smul_smul]
    congr 1; linear_combination 4 * Complex.I_mul_I
  have s1 : ∑ p, Mk p * Mk p = (-18 : ℂ) • 1 := by
    unfold Mk
    simp only [← mul_kronecker_mul, Fintype.sum_prod_type, G_sq]
    have : ∀ i : Fin 9, ∑ a, (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ (E a * E a) = (-2 : ℂ) • 1 := fun _ => by
      rw [← one_kronecker_one, ← kronecker_smul, ← E_sq_sum]
      ext x y; simp [kroneckerMap_apply, Matrix.sum_apply, mul_sum]
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have s2 : ∑ p, Mk p * Mk q * Mk p = (7 : ℂ) • Mk q := by
    unfold Mk
    simp only [← mul_kronecker_mul, Fintype.sum_prod_type]
    have : ∑ i : Fin 9, ∑ a : Fin 3, (G i * G q.1 * G i) ⊗ₖ (E a * E q.2 * E a) = (∑ i, G i * G q.1 * G i) ⊗ₖ (∑ a, E a * E q.2 * E a) := by
      ext x y; simp only [kroneckerMap_apply, Matrix.sum_apply]; rw [sum_mul_sum]
    rw [this, G_conj_sum, E_conj_sum, smul_kronecker, kronecker_smul, smul_smul]; norm_num
  have s3 : ∑ p, (Mk p * (Mk p * Mk q - Mk q * Mk p) - (Mk p * Mk q - Mk q * Mk p) * Mk p) = (-50 : ℂ) • Mk q := by
    have : ∀ p, Mk p * (Mk p * Mk q - Mk q * Mk p) - (Mk p * Mk q - Mk q * Mk p) * Mk p = Mk p * Mk p * Mk q + Mk q * (Mk p * Mk p) - (2 : ℂ) • (Mk p * Mk q * Mk p) := fun p => by
      rw [Matrix.mul_sub, Matrix.sub_mul, two_smul]; simp only [Matrix.mul_assoc]; abel
    simp only [this, sum_sub_distrib, sum_add_distrib, ← smul_sum]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, s1, s2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]; module
  rw [sum_congr rfl fun p _ => h p, ← smul_sum, ← X_sum, s3, X_smul, smul_smul]
  unfold K; norm_num

/-- `Σ_{i<j} [S_ij, [S_ij, K_q]] = 128 K_q`. -/
theorem double_S (q : Fin 9 × Fin 3) : ∑ i : Fin 9, ∑ j : Fin 9, (if i < j then
    S θ i j * (S θ i j * K θ q - K θ q * S θ i j) - (S θ i j * K θ q - K θ q * S θ i j) * S θ i j else 0) = (128 : ℂ) • K θ q := by
  obtain ⟨k, a⟩ := q
  have h (i j : Fin 9) : (if i < j then
    S θ i j * (S θ i j * K θ (k, a) - K θ (k, a) * S θ i j) - (S θ i j * K θ (k, a) - K θ (k, a) * S θ i j) * S θ i j else 0) =
      ((if i < j then (if j = k then 16 else 0) + (if i = k then 16 else 0) else 0 : ℤ) : ℂ) • K θ (k, a) := by
    by_cases hl : i < j
    · have hij := ne_of_lt hl
      rw [ite_eq_left hl, ite_eq_left hl, S_K car hij, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      have e1 := S_K car hij i a
      have e2 := S_K car hij j a
      rw [ite_eq_right hij.symm, ite_eq_left rfl] at e1
      rw [ite_eq_left rfl, ite_eq_right hij] at e2
      by_cases hj : j = k
      · subst hj
        rw [ite_eq_left rfl, ite_eq_right hij, sub_zero, e1, ite_eq_left rfl, ite_eq_right hij, smul_smul, zero_sub, smul_neg, ← neg_smul]
        congr 1; push_cast; linear_combination (-16) * Complex.I_mul_I
      · by_cases hi : i = k
        · subst hi
          rw [ite_eq_right hj, ite_eq_left rfl, zero_sub, mul_neg, neg_mul, ← neg_sub', e2, ite_eq_right hj, ite_eq_left rfl, sub_zero, smul_neg, smul_smul, ← neg_smul]
          congr 1; push_cast; linear_combination (-16) * Complex.I_mul_I
        · simp [hj, hi]
    · rw [ite_eq_right hl, ite_eq_right hl]; simp
  have c : ∀ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9, (if i < j then (if j = k then 16 else 0) + (if i = k then 16 else 0) else 0 : ℤ) = 128 := by decide +kernel
  simp only [h, ← sum_smul]
  congr 1; exact_mod_cast c k

/-- `Σ_a [C_a, [C_a, K_q]] = 8 K_q`. -/
theorem double_C (q : Fin 9 × Fin 3) : ∑ a, (C θ a * (C θ a * K θ q - K θ q * C θ a) - (C θ a * K θ q - K θ q * C θ a) * C θ a) = (8 : ℂ) • K θ q := by
  obtain ⟨i, b⟩ := q
  have h (a : Fin 3) : C θ a * (C θ a * K θ (i, b) - K θ (i, b) * C θ a) - (C θ a * K θ (i, b) - K θ (i, b) * C θ a) * C θ a =
      ∑ d, ((-4 * ∑ c, eps a b c * eps a c d : ℤ) : ℂ) • K θ (i, d) := by
    rw [C_K car, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sum, sum_mul, ← sum_sub_distrib]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, C_K car, smul_sum, smul_smul]
    rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
    rw [← sum_smul]; congr 1; push_cast; rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    linear_combination (4 * (eps a b c : ℂ) * (eps a c d : ℂ)) * Complex.I_mul_I
  have c : ∀ b d : Fin 3, ∑ a, (-4 * ∑ c, eps a b c * eps a c d : ℤ) = if d = b then 8 else 0 := by decide
  simp only [h]; rw [sum_comm]
  simp only [← sum_smul, ← Int.cast_sum, c]
  simp

/-! ### The Ward decomposition -/

/-- `F_pq = γⁱγʲ ⊗ e_ab`, `p = (i,a)`, `q = (j,b)`. -/
def F (p q : Fin 9 × Fin 3) : Matrix Idx Idx ℂ := (G p.1 * G q.1) ⊗ₖ u p.2 q.2

theorem u_eps (a b : Fin 3) : u a b - u b a = ∑ c, (eps a b c : ℂ) • E c := by
  have e := EE car a b
  rw [E_mul, E_mul, neg_eq_iff_eq_neg.symm] at e
  rw [← e]; simp only [eq_comm (a := b) (b := a)]; abel

theorem F_trace (p q : Fin 9 × Fin 3) : (F p q).trace = if p = q then 16 else 0 := by
  have h : ∀ i j : Fin 9, ∑ α, e2 i j α α = if i = j then 16 else 0 := by decide +kernel
  have h' : (G p.1 * G q.1).trace = if p.1 = q.1 then 16 else 0 := by
    have := congrArg (Int.cast : ℤ → ℂ) (h p.1 q.1)
    push_cast at this
    rw [← this]; exact sum_congr rfl fun α _ => G_two _ _ _ _
  have hu : (u p.2 q.2).trace = if p.2 = q.2 then 1 else 0 := by
    unfold u Matrix.trace; simp only [Matrix.diag]
    by_cases e : p.2 = q.2
    · simp [e]
    · rw [ite_eq_right e]; exact sum_eq_zero fun c _ => ite_eq_right fun k => e (k.1.trans k.2.symm)
  unfold F
  rw [Matrix.trace_kronecker, h', hu]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

/-- **The Ward decomposition** of the traceless correction coefficient:
`2 θᵀ F_pq θ - 16 δ_pq = -½ [K_p, K_q] - 2i δ_ab S_ij - 2i δ_ij Σ_c ε_abc C_c`. -/
theorem ward (p q : Fin 9 × Fin 3) : (2 : ℂ) • D θ (F p q) - (if p = q then 16 else 0 : ℂ) • (1 : A) =
    (-1 / 2 : ℂ) • (K θ p * K θ q - K θ q * K θ p) + (-2 * Complex.I) • ((if p.2 = q.2 then S θ p.1 q.1 else 0)
      + (if p.1 = q.1 then ∑ c, (eps p.2 q.2 c : ℂ) • C θ c else 0)) := by
  obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q
  rw [two_D car, F_trace car, add_sub_cancel_right]
  have hM : F (i, a) (j, b) - (F (i, a) (j, b))ᵀ = (Mk (i, a) * Mk (j, b) - Mk (j, b) * Mk (i, a)) +
      ((if a = b then 2 else 0 : ℂ) • (if i = j then 0 else Ms i j) + (if i = j then 2 else 0 : ℂ) • ∑ c, (eps a b c : ℂ) • Mc c) := by
    have ut : (u a b)ᵀ = u b a := by
      ext x y; change (if a = y ∧ b = x then (1 : ℂ) else 0) = if b = x ∧ a = y then 1 else 0; simp only [and_comm]
    have mc : ∑ c, (eps a b c : ℂ) • Mc c = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ (u a b - u b a) := by
      rw [u_eps car]; unfold Mc; ext x y
      simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun c _ => by ring
    rw [mc]; unfold F Mk Ms
    rw [← kroneckerMap_transpose, ut, Matrix.transpose_mul, G_symm, G_symm, ← mul_kronecker_mul, ← mul_kronecker_mul, E_mul, E_mul]
    by_cases hij : i = j
    · subst hij
      rw [G_sq]; ext x y
      simp only [ite_true, kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, eq_comm (a := b) (b := a)]
      ring
    · rw [G_anti (Ne.symm hij)]; ext x y
      simp only [ite_eq_right hij, kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, eq_comm (a := b) (b := a)]
      split_ifs <;> ring
  have h1 : D θ (Mk (i, a) * Mk (j, b) - Mk (j, b) * Mk (i, a)) = (-1 / 2 : ℂ) • (K θ (i, a) * K θ (j, b) - K θ (j, b) * K θ (i, a)) := by
    unfold K
    rw [X_bracket car (Mk_skew _) (Mk_skew _), D_X, smul_smul, ← neg_smul]; congr 1; ring
  have h2 : D θ (if i = j then 0 else Ms i j) = -(Complex.I • S θ i j) := by
    unfold S; split_ifs
    · rw [D_zero, smul_zero, neg_zero]
    · exact D_X θ _
  have h3 : D θ (∑ c, (eps a b c : ℂ) • Mc c) = -(Complex.I • ∑ c, (eps a b c : ℂ) • C θ c) := by
    rw [D_X, X_sum]; simp only [X_smul]; rfl
  rw [hM, D_add, D_add, D_smul, D_smul, h1, h2, h3]
  dsimp only
  split_ifs <;> module

end Comm

#print axioms casimir
#print axioms S_K
#print axioms C_K
#print axioms double_K
#print axioms double_S
#print axioms double_C
#print axioms ward

end
end FCP.CasimirAlgebra
