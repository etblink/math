import Mathlib

/-! LOCAL CANDIDATE, not qualified. The mixed-type multiplier in an abstract complex algebra, and its two transformation laws.

Data: space components `X k A`, Majoranas `θ s A`, gamma matrices `g k`. With `K b = Σ_i Σ_A Σ_s (g i) b s X_iA θ_sA` (this is `r N_b`) put

    tri p k l   = Σ_A Σ_j (p·X)_A X_jA Σ_ab Alt(g_j, k·g, l·g)_ab K_a K_b,
    mixed n z w = (Σ_A (z·X)_A²)^n tri z z w.

`mixed (m-1) z w` is `r² A_m`, with `Alt` the signed average (factor `1/6`).

* `Turns T S s`: `T` moves the data by the matrices `S` (space) and `s` (spin). Then `T (mixed n z w) = mixed n (S z) (S w) T`.
* `Der T D σ`: the same for commutators. If `D z = λ z` and `D w = μ w + ν z`, then `[T, mixed n z w] = ((2n+2)λ + μ) mixed n z w`.

No analysis, no Clifford relation and no condition on `z`, `w` beyond the eigenvector equations is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FCP.MixedAlgebra
noncomputable section
open Matrix Finset
variable {ι κ n E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n] [Ring E] [Algebra ℂ E]

/-- The signed average over the six orders of three factors. -/
def alt3 (a b c : Matrix n n ℂ) : Matrix n n ℂ := (1 / 6 : ℂ) • (a * b * c + b * c * a + c * a * b - b * a * c - a * c * b - c * b * a)

/-- `Σ_ab M_ab K_a K_b`. -/
def quad (K : n → E) (M : Matrix n n ℂ) : E := ∑ a, ∑ b, M a b • (K a * K b)
/-- `u·X`. -/
def xv (X : ι → κ → E) (u : ι → ℂ) (A : κ) : E := ∑ k, u k • X k A
/-- `u·g`. -/
def gv (g : ι → Matrix n n ℂ) (u : ι → ℂ) : Matrix n n ℂ := ∑ k, u k • g k
/-- `r N_b`. -/
def slash (g : ι → Matrix n n ℂ) (X : ι → κ → E) (θ : n → κ → E) (b : n) : E := ∑ i, ∑ A, ∑ s, g i b s • (X i A * θ s A)

def tri (g : ι → Matrix n n ℂ) (X : ι → κ → E) (K : n → E) (p k l : ι → ℂ) : E :=
  ∑ A, ∑ j, xv X p A * X j A * quad K (alt3 (g j) (gv g k) (gv g l))
def scal (X : ι → κ → E) (z : ι → ℂ) : E := ∑ A, xv X z A * xv X z A
def mixed (g : ι → Matrix n n ℂ) (X : ι → κ → E) (K : n → E) (N : ℕ) (z w : ι → ℂ) : E := scal X z ^ N * tri g X K z z w

/-! ### Linearity. -/

theorem quad_add (K : n → E) (M M' : Matrix n n ℂ) : quad K (M + M') = quad K M + quad K M' := by
  simp only [quad, Matrix.add_apply, add_smul, sum_add_distrib]
theorem quad_smul (K : n → E) (c : ℂ) (M : Matrix n n ℂ) : quad K (c • M) = c • quad K M := by
  simp only [quad, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]
theorem quad_zero (K : n → E) : quad K (0 : Matrix n n ℂ) = 0 := by simp [quad]
theorem quad_sum {α : Type*} (t : Finset α) (K : n → E) (M : α → Matrix n n ℂ) : quad K (∑ i ∈ t, M i) = ∑ i ∈ t, quad K (M i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [quad_zero]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, quad_add, ih]

theorem alt3_add_left (a a' b c : Matrix n n ℂ) : alt3 (a + a') b c = alt3 a b c + alt3 a' b c := by
  unfold alt3; rw [← smul_add]; congr 1; noncomm_ring
theorem alt3_smul_left (r : ℂ) (a b c : Matrix n n ℂ) : alt3 (r • a) b c = r • alt3 a b c := by
  unfold alt3; simp only [smul_mul_assoc, mul_smul_comm]; module
theorem alt3_sum_left {α : Type*} (t : Finset α) (r : α → ℂ) (a : α → Matrix n n ℂ) (b c : Matrix n n ℂ) : alt3 (∑ i ∈ t, r i • a i) b c = ∑ i ∈ t, r i • alt3 (a i) b c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [alt3]
  | insert i t hi ih => rw [sum_insert hi, sum_insert hi, alt3_add_left, alt3_smul_left, ih]
/-- Two equal entries. -/
theorem alt3_same (a b : Matrix n n ℂ) : alt3 a b b = 0 := by
  unfold alt3; rw [show a * b * b + b * b * a + b * a * b - b * a * b - a * b * b - b * b * a = 0 by abel, smul_zero]

/-! ### The finite law. -/

/-- `T` intertwines the data with their images under `S` and `s`. The last relation is the literal `kinetic_gamma_contraction` of the source. -/
structure Turns (g : ι → Matrix n n ℂ) (X : ι → κ → E) (θ : n → κ → E) (T : E) (S : Matrix ι ι ℂ) (s : Matrix n n ℂ) : Prop where
  space : ∀ k A, T * X k A = ∑ l, S l k • (X l A * T)
  spin : ∀ b A, T * θ b A = ∑ a, s a b • (θ a A * T)
  orth : S * Sᵀ = 1
  orth' : Sᵀ * S = 1
  sorth : sᵀ * s = 1
  gamma : ∀ l, sᵀ * g l = ∑ i, S l i • (g i * sᵀ)

section Finite
variable {g : ι → Matrix n n ℂ} {X : ι → κ → E} {θ : n → κ → E} {T : E} {S : Matrix ι ι ℂ} {s : Matrix n n ℂ}

theorem Turns.conj (h : Turns g X θ T S s) (k : ι) : s * g k * sᵀ = ∑ l, S l k • g l := by
  have hs : s * sᵀ = 1 := mul_eq_one_comm.mp h.sorth
  have e : ∀ l, g l = ∑ i, S l i • (s * g i * sᵀ) := fun l => by
    calc g l = s * (sᵀ * g l) := by rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
      _ = _ := by rw [h.gamma l, Matrix.mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_smul_comm, Matrix.mul_assoc]
  have o : ∀ i, ∑ l, S l k * S l i = if k = i then 1 else 0 := fun i => by
    have := congrFun (congrFun h.orth' k) i
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  symm
  calc ∑ l, S l k • g l = ∑ l, ∑ i, (S l k * S l i) • (s * g i * sᵀ) := sum_congr rfl fun l _ => by
        conv_lhs => rw [e l]
        rw [smul_sum]; exact sum_congr rfl fun i _ => smul_smul _ _ _
    _ = ∑ i, (∑ l, S l k * S l i) • (s * g i * sᵀ) := by rw [sum_comm]; exact sum_congr rfl fun i _ => (sum_smul ..).symm
    _ = _ := by simp only [o, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

/-- **`T N_b = Σ_a s_ab N_a T`**: the index of `N` moves like that of the charges. -/
theorem Turns.slash_law (h : Turns g X θ T S s) (b : n) : T * slash g X θ b = ∑ a, s a b • (slash g X θ a * T) := by
  have hg : ∀ l a, ∑ i, S l i * ∑ t, g i b t * s a t = ∑ c, s c b * g l c a := fun l a => by
    have := congrFun (congrFun (h.gamma l) b) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this.symm
  have e : ∀ i A t, T * (X i A * θ t A) = ∑ l, ∑ a, (S l i * s a t) • (X l A * θ a A * T) := fun i A t => by
    rw [← mul_assoc, h.space, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, mul_assoc, h.spin, mul_sum, smul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_smul_comm, smul_smul, mul_assoc]
  calc T * slash g X θ b = ∑ i, ∑ A, ∑ t, ∑ l, ∑ a, (g i b t * (S l i * s a t)) • (X l A * θ a A * T) := by
        simp only [slash, mul_sum, mul_smul_comm, e, smul_sum, smul_smul]
    _ = ∑ A, ∑ l, ∑ a, (∑ i, S l i * ∑ t, g i b t * s a t) • (X l A * θ a A * T) := by
        rw [sum_comm]
        refine sum_congr rfl fun A _ => ?_
        simp only [mul_sum, sum_smul]
        calc _ = ∑ i, ∑ l, ∑ a, ∑ t, (g i b t * (S l i * s a t)) • (X l A * θ a A * T) := sum_congr rfl fun i _ => by
              rw [sum_comm]; exact sum_congr rfl fun l _ => sum_comm
          _ = ∑ l, ∑ i, ∑ a, ∑ t, (g i b t * (S l i * s a t)) • (X l A * θ a A * T) := sum_comm
          _ = _ := sum_congr rfl fun l _ => by
              rw [sum_comm]
              exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun t _ => by congr 1; ring
    _ = ∑ A, ∑ l, ∑ a, ∑ c, (s c b * g l c a) • (X l A * θ a A * T) := by simp only [hg, sum_smul]
    _ = ∑ c, ∑ l, ∑ A, ∑ a, (s c b * g l c a) • (X l A * θ a A * T) := by
        calc _ = ∑ A, ∑ l, ∑ c, ∑ a, (s c b * g l c a) • (X l A * θ a A * T) := sum_congr rfl fun A _ => sum_congr rfl fun l _ => sum_comm
          _ = ∑ A, ∑ c, ∑ l, ∑ a, (s c b * g l c a) • (X l A * θ a A * T) := sum_congr rfl fun A _ => sum_comm
          _ = ∑ c, ∑ A, ∑ l, ∑ a, (s c b * g l c a) • (X l A * θ a A * T) := sum_comm
          _ = _ := sum_congr rfl fun c _ => sum_comm
    _ = _ := by
        simp only [slash, sum_mul, smul_sum, smul_mul_assoc, smul_smul]

theorem Turns.xv_law (h : Turns g X θ T S s) (u : ι → ℂ) (A : κ) : T * xv X u A = xv X (S *ᵥ u) A * T := by
  simp only [xv, mul_sum, mul_smul_comm, h.space, sum_mul, smul_mul_assoc, smul_sum, smul_smul, Matrix.mulVec, dotProduct, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_comm]

theorem Turns.gv_law (h : Turns g X θ T S s) (u : ι → ℂ) : s * gv g u * sᵀ = gv g (S *ᵥ u) := by
  simp only [gv, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc, h.conj, smul_sum, smul_smul, Matrix.mulVec, dotProduct, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_comm]

theorem Turns.quad_law (h : Turns g X θ T S s) (M : Matrix n n ℂ) : T * quad (slash g X θ) M = quad (slash g X θ) (s * M * sᵀ) * T := by
  set K := slash g X θ
  have e : ∀ a b, T * (K a * K b) = ∑ c, ∑ d, (s c a * s d b) • (K c * K d * T) := fun a b => by
    rw [← mul_assoc, h.slash_law, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, mul_assoc, h.slash_law, mul_sum, smul_sum]
    exact sum_congr rfl fun d _ => by rw [mul_smul_comm, smul_smul, mul_assoc]
  calc _ = ∑ a, ∑ b, ∑ c, ∑ d, (M a b * (s c a * s d b)) • (K c * K d * T) := by
        simp only [quad, mul_sum, mul_smul_comm, e, smul_sum, smul_smul]
    _ = ∑ c, ∑ d, ∑ a, ∑ b, (M a b * (s c a * s d b)) • (K c * K d * T) := by
        calc _ = ∑ a, ∑ c, ∑ b, ∑ d, (M a b * (s c a * s d b)) • (K c * K d * T) := sum_congr rfl fun a _ => sum_comm
          _ = ∑ c, ∑ a, ∑ b, ∑ d, (M a b * (s c a * s d b)) • (K c * K d * T) := sum_comm
          _ = ∑ c, ∑ a, ∑ d, ∑ b, (M a b * (s c a * s d b)) • (K c * K d * T) := sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_comm
          _ = _ := sum_congr rfl fun c _ => sum_comm
    _ = _ := by
        simp only [quad, sum_mul, smul_mul_assoc]
        refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
        rw [← sum_congr rfl fun a _ => sum_smul .., ← sum_smul]
        congr 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem conj_alt3 (hs : sᵀ * s = 1) (a b c : Matrix n n ℂ) : s * alt3 a b c * sᵀ = alt3 (s * a * sᵀ) (s * b * sᵀ) (s * c * sᵀ) := by
  have e : ∀ a b c : Matrix n n ℂ, s * a * sᵀ * (s * b * sᵀ) * (s * c * sᵀ) = s * (a * b * c) * sᵀ := fun a b c => by
    calc _ = s * a * (sᵀ * s) * b * (sᵀ * s) * c * sᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  unfold alt3
  simp only [e, mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]

/-- Contraction of the free index. -/
theorem contract (hS : S * Sᵀ = 1) (F : ι → ι → E) : ∑ j, ∑ l, ∑ m, (S l j * S m j) • F l m = ∑ l, F l l := by
  have o : ∀ l m, ∑ j, S l j * S m j = if l = m then 1 else 0 := fun l m => by
    have := congrFun (congrFun hS l) m
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  simp only [← sum_smul, o, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

theorem Turns.tri_law (h : Turns g X θ T S s) (p k l : ι → ℂ) :
    T * tri g X (slash g X θ) p k l = tri g X (slash g X θ) (S *ᵥ p) (S *ᵥ k) (S *ᵥ l) * T := by
  set K := slash g X θ
  simp only [tri, mul_sum, sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [← contract h.orth fun a b => xv X (S *ᵥ p) A * X a A * quad K (alt3 (g b) (gv g (S *ᵥ k)) (gv g (S *ᵥ l))) * T]
  refine sum_congr rfl fun j _ => ?_
  have hq : T * quad K (alt3 (g j) (gv g k) (gv g l)) =
      ∑ m, S m j • (quad K (alt3 (g m) (gv g (S *ᵥ k)) (gv g (S *ᵥ l))) * T) := by
    rw [h.quad_law, conj_alt3 h.sorth, h.conj, h.gv_law, h.gv_law, alt3_sum_left, quad_sum, sum_mul]
    exact sum_congr rfl fun m _ => by rw [quad_smul, smul_mul_assoc]
  calc _ = xv X (S *ᵥ p) A * (T * X j A) * quad K (alt3 (g j) (gv g k) (gv g l)) := by
        rw [← mul_assoc, ← mul_assoc, h.xv_law]; simp only [mul_assoc]
    _ = ∑ a, S a j • (xv X (S *ᵥ p) A * X a A * (T * quad K (alt3 (g j) (gv g k) (gv g l)))) := by
        rw [h.space, mul_sum, sum_mul]
        exact sum_congr rfl fun a _ => by rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
    _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        rw [hq, mul_sum, smul_sum]
        exact sum_congr rfl fun m _ => by rw [mul_smul_comm, smul_smul, mul_assoc _ _ T]

theorem Turns.scal_law (h : Turns g X θ T S s) (z : ι → ℂ) : T * scal X z = scal X (S *ᵥ z) * T := by
  simp only [scal, mul_sum, sum_mul]
  exact sum_congr rfl fun A _ => by rw [← mul_assoc, h.xv_law, mul_assoc, h.xv_law, mul_assoc]

/-- **The finite law.** -/
theorem Turns.mixed_law (h : Turns g X θ T S s) (N : ℕ) (z w : ι → ℂ) :
    T * mixed g X (slash g X θ) N z w = mixed g X (slash g X θ) N (S *ᵥ z) (S *ᵥ w) * T := by
  have hp : ∀ N : ℕ, T * scal X z ^ N = scal X (S *ᵥ z) ^ N * T := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h.scal_law, ← mul_assoc, ← pow_succ]
  unfold mixed
  rw [← mul_assoc, hp, mul_assoc, h.tri_law, mul_assoc]
end Finite

/-! ### The infinitesimal law. -/

/-- `T` acts on the data by commutators with the matrices `D` (space) and `σ` (spin). -/
structure Der (g : ι → Matrix n n ℂ) (X : ι → κ → E) (θ : n → κ → E) (T : E) (D : Matrix ι ι ℂ) (σ : Matrix n n ℂ) : Prop where
  space : ∀ k A, T * X k A = X k A * T + ∑ l, D l k • X l A
  spin : ∀ b A, T * θ b A = θ b A * T + ∑ a, σ a b • θ a A
  skew : Dᵀ = -D
  sskew : σᵀ = -σ
  gamma : ∀ k, σ * g k - g k * σ = ∑ l, D l k • g l

section Infinitesimal
variable {g : ι → Matrix n n ℂ} {X : ι → κ → E} {θ : n → κ → E} {T T' : E} {D D' : Matrix ι ι ℂ} {σ σ' : Matrix n n ℂ}

theorem Der.add (h : Der g X θ T D σ) (h' : Der g X θ T' D' σ') : Der g X θ (T + T') (D + D') (σ + σ') where
  space k A := by simp only [add_mul, mul_add, h.space, h'.space, Matrix.add_apply, add_smul, sum_add_distrib]; abel
  spin b A := by simp only [add_mul, mul_add, h.spin, h'.spin, Matrix.add_apply, add_smul, sum_add_distrib]; abel
  skew := by rw [transpose_add, h.skew, h'.skew, neg_add]
  sskew := by rw [transpose_add, h.sskew, h'.sskew, neg_add]
  gamma k := by simp only [Matrix.add_apply, add_smul, sum_add_distrib, ← h.gamma, ← h'.gamma, Matrix.add_mul, Matrix.mul_add]; abel

theorem Der.smul (c : ℂ) (h : Der g X θ T D σ) : Der g X θ (c • T) (c • D) (c • σ) where
  space k A := by simp only [smul_mul_assoc, mul_smul_comm, h.space, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sum]
  spin b A := by simp only [smul_mul_assoc, mul_smul_comm, h.spin, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sum]
  skew := by rw [transpose_smul, h.skew, smul_neg]
  sskew := by rw [transpose_smul, h.sskew, smul_neg]
  gamma k := by simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, ← h.gamma, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem Der.slash_law (h : Der g X θ T D σ) (b : n) : T * slash g X θ b = slash g X θ b * T + ∑ a, σ a b • slash g X θ a := by
  have hg : ∀ l a, ∑ i, D l i * g i b a + ∑ t, g l b t * σ a t = ∑ c, σ c b * g l c a := fun l a => by
    have e := congrFun (congrFun (h.gamma l) b) a
    have d : ∀ i, D l i = -D i l := fun i => congrFun (congrFun h.skew i) l
    have s : ∀ x y, σ x y = -σ y x := fun x y => congrFun (congrFun h.sskew y) x
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
    have e1 : ∑ i, D l i * g i b a = -∑ i, D i l * g i b a := by rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [d, neg_mul]
    have e2 : ∑ t, g l b t * σ a t = -∑ t, g l b t * σ t a := by rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => by rw [s a t, mul_neg]
    have e3 : ∑ c, σ c b * g l c a = -∑ c, σ b c * g l c a := by rw [← sum_neg_distrib]; exact sum_congr rfl fun c _ => by rw [s c b, neg_mul]
    rw [e1, e2, e3, ← e]; ring
  have e : ∀ i A t, T * (X i A * θ t A) = X i A * θ t A * T + (∑ l, D l i • (X l A * θ t A) + ∑ a, σ a t • (X i A * θ a A)) := fun i A t => by
    rw [← mul_assoc, h.space, add_mul, mul_assoc, h.spin, mul_add, sum_mul, mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
  have key : ∑ i, ∑ A, ∑ t, g i b t • (∑ l, D l i • (X l A * θ t A) + ∑ a, σ a t • (X i A * θ a A)) = ∑ a, σ a b • slash g X θ a := by
    calc _ = ∑ A, ∑ l, ∑ a, (∑ i, D l i * g i b a + ∑ t, g l b t * σ a t) • (X l A * θ a A) := by
          rw [sum_comm]
          refine sum_congr rfl fun A _ => ?_
          simp only [smul_add, sum_add_distrib, add_smul, smul_sum, smul_smul, sum_smul]
          congr 1
          · calc _ = ∑ i, ∑ l, ∑ t, (g i b t * D l i) • (X l A * θ t A) := sum_congr rfl fun i _ => sum_comm
              _ = ∑ l, ∑ i, ∑ t, (g i b t * D l i) • (X l A * θ t A) := sum_comm
              _ = _ := sum_congr rfl fun l _ => by rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by rw [mul_comm]
          · exact sum_congr rfl fun l _ => sum_comm
      _ = ∑ A, ∑ l, ∑ a, ∑ c, (σ c b * g l c a) • (X l A * θ a A) := by simp only [hg, sum_smul]
      _ = ∑ A, ∑ l, ∑ c, ∑ a, (σ c b * g l c a) • (X l A * θ a A) := sum_congr rfl fun A _ => sum_congr rfl fun l _ => sum_comm
      _ = ∑ A, ∑ c, ∑ l, ∑ a, (σ c b * g l c a) • (X l A * θ a A) := sum_congr rfl fun A _ => sum_comm
      _ = ∑ c, ∑ A, ∑ l, ∑ a, (σ c b * g l c a) • (X l A * θ a A) := sum_comm
      _ = ∑ c, ∑ l, ∑ A, ∑ a, (σ c b * g l c a) • (X l A * θ a A) := sum_congr rfl fun c _ => sum_comm
      _ = _ := by simp only [slash, smul_sum, smul_smul]
  rw [← key]
  simp only [slash, mul_sum, mul_smul_comm, e, sum_mul, smul_mul_assoc, smul_add, sum_add_distrib]

theorem Der.xv_law (h : Der g X θ T D σ) (u : ι → ℂ) (A : κ) : T * xv X u A = xv X u A * T + xv X (D *ᵥ u) A := by
  simp only [xv, mul_sum, mul_smul_comm, h.space, sum_mul, smul_mul_assoc, smul_add, sum_add_distrib, smul_sum, smul_smul, Matrix.mulVec, dotProduct, sum_smul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_comm]

theorem Der.gv_law (h : Der g X θ T D σ) (u : ι → ℂ) : σ * gv g u - gv g u * σ = gv g (D *ᵥ u) := by
  have e : σ * gv g u - gv g u * σ = ∑ k, u k • (σ * g k - g k * σ) := by
    simp only [gv, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub]
  rw [e]
  simp only [h.gamma, gv, smul_sum, smul_smul, Matrix.mulVec, dotProduct, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_comm]

theorem Der.quad_law (h : Der g X θ T D σ) (M : Matrix n n ℂ) :
    T * quad (slash g X θ) M = quad (slash g X θ) M * T + quad (slash g X θ) (σ * M - M * σ) := by
  set K := slash g X θ
  have s : ∀ x y, σ x y = -σ y x := fun x y => congrFun (congrFun h.sskew y) x
  have e : ∀ a b, T * (K a * K b) = K a * K b * T + (∑ c, σ c a • (K c * K b) + ∑ c, σ c b • (K a * K c)) := fun a b => by
    rw [← mul_assoc, h.slash_law, add_mul, mul_assoc, h.slash_law, mul_add, sum_mul, mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
  have key : ∑ a, ∑ b, M a b • (∑ c, σ c a • (K c * K b) + ∑ c, σ c b • (K a * K c)) = quad K (σ * M - M * σ) := by
    have e1 : ∑ a, ∑ b, M a b • ∑ c, σ c a • (K c * K b) = ∑ c, ∑ b, (σ * M) c b • (K c * K b) := by
      simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
      calc _ = ∑ a, ∑ c, ∑ b, (M a b * σ c a) • (K c * K b) := sum_congr rfl fun a _ => sum_comm
        _ = ∑ c, ∑ a, ∑ b, (M a b * σ c a) • (K c * K b) := sum_comm
        _ = _ := sum_congr rfl fun c _ => by rw [sum_comm]; exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [mul_comm]
    have e2 : ∑ a, ∑ b, M a b • ∑ c, σ c b • (K a * K c) = -∑ a, ∑ c, (M * σ) a c • (K a * K c) := by
      simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by rw [s c b, mul_neg, neg_smul]
    simp only [smul_add, sum_add_distrib]
    rw [e1, e2]
    simp only [quad, Matrix.sub_apply, sub_smul, sum_sub_distrib]; abel
  rw [← key]
  simp only [quad, mul_sum, mul_smul_comm, e, sum_mul, smul_mul_assoc, smul_add, sum_add_distrib]

/-- The commutator with `σ` is a derivation of `Alt`. -/
theorem der_alt3 (a b c : Matrix n n ℂ) : σ * alt3 a b c - alt3 a b c * σ = alt3 (σ * a - a * σ) b c + alt3 a (σ * b - b * σ) c + alt3 a b (σ * c - c * σ) := by
  unfold alt3
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add, ← smul_add]
  congr 1; noncomm_ring

theorem Der.tri_law (h : Der g X θ T D σ) (p k l : ι → ℂ) : T * tri g X (slash g X θ) p k l = tri g X (slash g X θ) p k l * T +
    (tri g X (slash g X θ) (D *ᵥ p) k l + tri g X (slash g X θ) p (D *ᵥ k) l + tri g X (slash g X θ) p k (D *ᵥ l)) := by
  set K := slash g X θ
  let q : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ → E := fun a b c => quad K (alt3 a b c)
  have hq : ∀ j, T * q (g j) (gv g k) (gv g l) = q (g j) (gv g k) (gv g l) * T +
      (∑ m, D m j • q (g m) (gv g k) (gv g l) + q (g j) (gv g (D *ᵥ k)) (gv g l) + q (g j) (gv g k) (gv g (D *ᵥ l))) := fun j => by
    simp only [q]
    rw [h.quad_law, der_alt3, h.gamma, h.gv_law, h.gv_law, quad_add, quad_add, alt3_sum_left, quad_sum]
    simp only [quad_smul]; rfl
  have hd : ∀ m j, D m j = -D j m := fun m j => congrFun (congrFun h.skew j) m
  -- the two terms on the summed index cancel
  have cancel : ∀ (y : E) (A : κ), ∑ j, (y * (∑ m, D m j • X m A) * q (g j) (gv g k) (gv g l) + y * X j A * ∑ m, D m j • q (g m) (gv g k) (gv g l)) = 0 := fun y A => by
    simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, sum_add_distrib]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_add_distrib]
    exact sum_eq_zero fun m _ => by rw [hd j m, neg_smul, neg_add_cancel]
  have step : ∀ (A : κ) (j : ι), T * (xv X p A * X j A * q (g j) (gv g k) (gv g l)) =
      xv X p A * X j A * q (g j) (gv g k) (gv g l) * T +
      ((xv X (D *ᵥ p) A * X j A * q (g j) (gv g k) (gv g l) + xv X p A * X j A * q (g j) (gv g (D *ᵥ k)) (gv g l) +
        xv X p A * X j A * q (g j) (gv g k) (gv g (D *ᵥ l))) +
       (xv X p A * (∑ m, D m j • X m A) * q (g j) (gv g k) (gv g l) + xv X p A * X j A * ∑ m, D m j • q (g m) (gv g k) (gv g l))) := fun A j => by
    have a1 := h.xv_law p A
    have a2 := h.space j A
    have a3 := hq j
    generalize q (g j) (gv g k) (gv g l) = Q at *
    generalize q (g j) (gv g (D *ᵥ k)) (gv g l) = Q1 at *
    generalize q (g j) (gv g k) (gv g (D *ᵥ l)) = Q2 at *
    generalize ∑ m, D m j • q (g m) (gv g k) (gv g l) = Q0 at *
    generalize ∑ m, D m j • X m A = Y at *
    generalize xv X p A = P at *
    generalize xv X (D *ᵥ p) A = P' at *
    calc T * (P * X j A * Q) = T * P * X j A * Q := by noncomm_ring
      _ = P * (T * X j A) * Q + P' * X j A * Q := by rw [a1]; noncomm_ring
      _ = P * X j A * (T * Q) + P * Y * Q + P' * X j A * Q := by rw [a2]; noncomm_ring
      _ = _ := by rw [a3]; noncomm_ring
  change T * ∑ A, ∑ j, xv X p A * X j A * q (g j) (gv g k) (gv g l) = (∑ A, ∑ j, xv X p A * X j A * q (g j) (gv g k) (gv g l)) * T +
    (∑ A, ∑ j, xv X (D *ᵥ p) A * X j A * q (g j) (gv g k) (gv g l) + ∑ A, ∑ j, xv X p A * X j A * q (g j) (gv g (D *ᵥ k)) (gv g l) +
      ∑ A, ∑ j, xv X p A * X j A * q (g j) (gv g k) (gv g (D *ᵥ l)))
  rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum, sum_mul, sum_congr rfl fun j _ => step A j, sum_add_distrib, sum_add_distrib, cancel, add_zero, sum_add_distrib, sum_add_distrib]

theorem xv_smul (c : ℂ) (u : ι → ℂ) (A : κ) : xv X (c • u) A = c • xv X u A := by
  simp only [xv, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]
theorem gv_smul (c : ℂ) (u : ι → ℂ) : gv g (c • u) = c • gv g u := by
  simp only [gv, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]
theorem gv_add (u v : ι → ℂ) : gv g (u + v) = gv g u + gv g v := by
  simp only [gv, Pi.add_apply, add_smul, sum_add_distrib]

theorem tri_first (K : n → E) (c : ℂ) (p k l : ι → ℂ) : tri g X K (c • p) k l = c • tri g X K p k l := by
  simp only [tri, xv_smul, smul_mul_assoc, smul_sum]
theorem tri_second (K : n → E) (c : ℂ) (p k l : ι → ℂ) : tri g X K p (c • k) l = c • tri g X K p k l := by
  have e : ∀ a b d : Matrix n n ℂ, alt3 a (c • b) d = c • alt3 a b d := fun a b d => by unfold alt3; simp only [smul_mul_assoc, mul_smul_comm]; module
  simp only [tri, gv_smul, e, quad_smul, mul_smul_comm, smul_sum]
/-- The first two weights: a multiple of `z` in the last place does not count. -/
theorem tri_third (K : n → E) (μ ν : ℂ) (p z w : ι → ℂ) : tri g X K p z (μ • w + ν • z) = μ • tri g X K p z w := by
  have e : ∀ a b d : Matrix n n ℂ, alt3 a b (μ • d + ν • b) = μ • alt3 a b d := fun a b d => by
    have h1 : alt3 a b (μ • d + ν • b) = μ • alt3 a b d + ν • alt3 a b b := by
      unfold alt3; simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_add, Matrix.add_mul]; module
    rw [h1, alt3_same, smul_zero, add_zero]
  simp only [tri, gv_add, gv_smul, e, quad_smul, mul_smul_comm, smul_sum]

theorem Der.scal_law (h : Der g X θ T D σ) {z : ι → ℂ} {a : ℂ} (hz : D *ᵥ z = a • z) (N : ℕ) : T * scal X z ^ N = scal X z ^ N * T + (2 * N * a) • scal X z ^ N := by
  have h1 : T * scal X z = scal X z * T + (2 * a) • scal X z := by
    simp only [scal, mul_sum, sum_mul, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    have e := h.xv_law z A
    rw [hz, xv_smul] at e
    generalize xv X z A = P at *
    calc T * (P * P) = T * P * P := by noncomm_ring
      _ = (P * T + a • P) * P := by rw [e]
      _ = P * (T * P) + a • (P * P) := by rw [add_mul, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [e, mul_add, mul_smul_comm, mul_assoc]; module
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h1, mul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc, add_assoc, ← add_smul]
    push_cast; congr 2; ring

/-- **The infinitesimal law.** -/
theorem Der.mixed_law (h : Der g X θ T D σ) {z w : ι → ℂ} {a μ ν : ℂ} (hz : D *ᵥ z = a • z) (hw : D *ᵥ w = μ • w + ν • z) (N : ℕ) :
    T * mixed g X (slash g X θ) N z w = mixed g X (slash g X θ) N z w * T + ((2 * N + 2) * a + μ) • mixed g X (slash g X θ) N z w := by
  unfold mixed
  have e := h.tri_law z z w
  rw [hz, hw, tri_first, tri_second, tri_third] at e
  rw [← mul_assoc, h.scal_law hz, add_mul, mul_assoc, e, smul_mul_assoc]
  generalize tri g X (slash g X θ) z z w = Q
  generalize scal X z ^ N = P
  simp only [mul_add, mul_smul_comm, mul_assoc]; module
end Infinitesimal

#print axioms Turns.mixed_law
#print axioms Der.mixed_law
end
end FCP.MixedAlgebra
