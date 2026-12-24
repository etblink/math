import RotationMultiplier

/-! LOCAL CANDIDATE, not qualified. Rotation generator as a sum of anticommutators, and its two covariance
commutators, in any complex algebra carrying commuting `x`, `p` with `[p, x] = -i`, and Majoranas `t` with `{t, t} = 1`.

The structure constants `f` are arbitrary: neither their symmetry nor a gauge condition is used.
Covariance is proved by one observation: every matrix that occurs commutes with `K = J - (i/2) γ^iγ^j`. -/
set_option autoImplicit false

namespace FCP.RotationAlgebra
noncomputable section
open Matrix OAI.BFSSGamma FCP.RotationMultiplier

variable {A C : Type*} [Ring A] [Algebra ℂ A] [Fintype C] [DecidableEq C]

/-! ### Fields linear in the Majoranas. -/

omit [Algebra ℂ A] in
theorem linear_anti {ι : Type*} [Fintype ι] [DecidableEq ι] (t u v : ι → A)
    (hC : ∀ r s, t r * t s + t s * t r = if r = s then 1 else 0)
    (hu : ∀ r s, u r * t s = t s * u r) (hv : ∀ r s, v r * t s = t s * v r) :
    (∑ s, t s * u s) * (∑ s, t s * v s) + (∑ s, t s * v s) * (∑ s, t s * u s) =
      ∑ s, v s * u s + ∑ r, ∑ s, t r * t s * (u r * v s - v s * u r) := by
  have h : ∀ r s, t r * u r * (t s * v s) + t s * v s * (t r * u r) =
      (if r = s then v s * u r else 0) + t r * t s * (u r * v s - v s * u r) := fun r s => by
    have e1 : t r * u r * (t s * v s) = t r * t s * (u r * v s) := by
      rw [mul_assoc, ← mul_assoc (u r), hu, mul_assoc, ← mul_assoc]
    have e2 : t s * v s * (t r * u r) = t s * t r * (v s * u r) := by
      rw [mul_assoc, ← mul_assoc (v s), hv, mul_assoc, ← mul_assoc]
    have e3 : t s * t r = (if r = s then 1 else 0) - t r * t s := by rw [← hC r s]; abel
    rw [e1, e2, e3]
    split_ifs <;> noncomm_ring
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun s r => t s * v s * (t r * u r)),
    ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem move {B : Type*} [AddCommMonoid B] {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] (F : I → J → K → B) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  rw [Finset.sum_comm (f := fun c a => ∑ b, F a b c)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-! ### The operators. -/
variable (G : Space → Mat) (f : C → C → C → ℝ) (x p : Space → C → A) (t : Spin → C → A)

/-- `x_i · p_j - x_j · p_i - (i/4) t γ^iγ^j t`. -/
def J (i j : Space) : A :=
  ∑ a, (x i a * p j a - x j a * p i a) -
    (Complex.I / 4) • ∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)

def kin (α : Spin) (s : Spin × C) : A := ∑ k, ((G k α s.1 : ℝ) : ℂ) • p k s.2
def pot (α : Spin) (s : Spin × C) : A :=
  ∑ b, ∑ c, ∑ k, ∑ l, ((1 / 2 * f s.2 b c * gammaTwo G k l α s.1 : ℝ) : ℂ) • (x k b * x l c)
def mult (i j : Space) (α : Spin) (s : Spin × C) : A := ∑ m, ((multiplier G i j m α s.1 : ℝ) : ℂ) • x m s.2

/-- The supercharge `t γ^k p_k + (1/2) f x x γ^{kl} t`. -/
def Q (α : Spin) : A := ∑ s : Spin × C, t s.1 s.2 * (kin G p α s + pot G f x α s)
/-- The rotation multiplier `x_m M^m t`. -/
def Lam (i j : Space) (α : Spin) : A := ∑ s : Spin × C, t s.1 s.2 * mult G x i j α s

/-- The relations used. -/
structure Relations : Prop where
  sym : ∀ k, (G k).IsSymm
  cliff : ∀ i j, G i * G j + G j * G i = (if i = j then 2 else 0) • (1 : Mat)
  xx : ∀ k a m b, x k a * x m b = x m b * x k a
  pp : ∀ k a m b, p k a * p m b = p m b * p k a
  px : ∀ k a m b, p k a * x m b - x m b * p k a = if k = m ∧ a = b then (-Complex.I) • 1 else 0
  xt : ∀ k a β b, x k a * t β b = t β b * x k a
  pt : ∀ k a β b, p k a * t β b = t β b * p k a
  car : ∀ α a β b, t α a * t β b + t β b * t α a = if α = β ∧ a = b then 1 else 0

variable {G f x p t}

section Identity
variable (h : Relations G x p t)
include h

omit [Fintype C] in
theorem sum_symm (B : Mat) (k : Space) : ∑ α, ∑ β, B α β * G k α β = trace (G k * B) := by
  rw [trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [diag_apply, mul_apply]
  exact Finset.sum_congr rfl fun α _ => by rw [← (h.sym k).apply α β]; ring

theorem mult_kin {i j : Space} (hij : i ≠ j) : ∑ α, ∑ s, mult G x i j α s * kin G p α s =
    ∑ a, (x i a * p j a - x j a * p i a) := by
  have e : ∀ α β a, mult G x i j α (β, a) * kin G p α (β, a) =
      ∑ m, ∑ k, ((multiplier G i j m α β * G k α β : ℝ) : ℂ) • (x m a * p k a) := fun α β a => by
    simp only [mult, kin, Finset.sum_mul_sum, smul_mul_smul_comm, Complex.ofReal_mul]
  simp only [Fintype.sum_prod_type, e]
  rw [move]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [move]
  have e2 : ∀ m k, ∑ α, ∑ β, ((multiplier G i j m α β * G k α β : ℝ) : ℂ) • (x m a * p k a) =
      (if m = i ∧ k = j then x m a * p k a else 0) - (if m = j ∧ k = i then x m a * p k a else 0) := fun m k => by
    simp only [← Finset.sum_smul, ← Complex.ofReal_sum]
    rw [sum_symm h, trace_kinetic G h.cliff hij]
    split_ifs <;> simp
  have e3 : ∀ m, ∑ α, ∑ β, ∑ k, ((multiplier G i j m α β * G k α β : ℝ) : ℂ) • (x m a * p k a) =
      ∑ k, ((if m = i ∧ k = j then x m a * p k a else 0) - (if m = j ∧ k = i then x m a * p k a else 0)) := fun m => by
    rw [move]; exact Finset.sum_congr rfl fun k _ => e2 m k
  simp only [e3, Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]

theorem mult_pot (i j : Space) : ∑ α, ∑ s, mult G x i j α s * pot G f x α s = 0 := by
  have ht : ∀ m k l, ∑ α, ∑ β, multiplier G i j m α β * gammaTwo G k l α β = 0 := fun m k l => by
    have h1 : (gammaTwo G k l)ᵀ = gammaTwo G l k := by
      simp only [gammaTwo, transpose_smul, transpose_sub, transpose_mul, (h.sym k).eq, (h.sym l).eq]
    calc _ = trace ((gammaTwo G k l)ᵀ * multiplier G i j m) := by
          rw [trace, Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [diag_apply, mul_apply]
          exact Finset.sum_congr rfl fun α _ => by rw [transpose_apply]; ring
      _ = 0 := by rw [h1, trace_potential G h.cliff]
  have e : ∀ α β a, mult G x i j α (β, a) * pot G f x α (β, a) = ∑ b, ∑ c, ∑ k, ∑ l, ∑ m,
      ((multiplier G i j m α β * gammaTwo G k l α β : ℝ) : ℂ) •
        (((1 / 2 * f a b c : ℝ) : ℂ) • (x m a * (x k b * x l c))) := fun α β a => by
    simp only [mult, pot, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_smul, ← Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    congr 2; ring
  simp only [Fintype.sum_prod_type, e]
  rw [move]; refine Finset.sum_eq_zero fun a _ => ?_
  rw [move]; refine Finset.sum_eq_zero fun b _ => ?_
  rw [move]; refine Finset.sum_eq_zero fun c _ => ?_
  rw [move]; refine Finset.sum_eq_zero fun k _ => ?_
  rw [move]; refine Finset.sum_eq_zero fun l _ => ?_
  rw [move]; refine Finset.sum_eq_zero fun m _ => ?_
  simp only [← Finset.sum_smul, ← Complex.ofReal_sum]
  rw [ht, Complex.ofReal_zero, zero_smul]

omit [Fintype C] in
theorem kin_mult_comm (i j : Space) (α : Spin) (r s : Spin × C) :
    kin G p α r * mult G x i j α s - mult G x i j α s * kin G p α r =
      if r.2 = s.2 then (-Complex.I * ((∑ k, G k α r.1 * multiplier G i j k α s.1 : ℝ) : ℂ)) • 1 else 0 := by
  have e : kin G p α r * mult G x i j α s - mult G x i j α s * kin G p α r =
      ∑ k, ∑ m, ((G k α r.1 * multiplier G i j m α s.1 : ℝ) : ℂ) • (p k r.2 * x m s.2 - x m s.2 * p k r.2) := by
    simp only [kin, mult, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (f := fun m k => (((multiplier G i j m α s.1 : ℝ) : ℂ) * ((G k α r.1 : ℝ) : ℂ)) • (x m s.2 * p k r.2)),
      ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, Complex.ofReal_mul, smul_sub,
      mul_comm ((multiplier G i j _ α s.1 : ℝ) : ℂ) ((G _ α r.1 : ℝ) : ℂ)]
  rw [e]
  simp only [h.px]
  by_cases hs : r.2 = s.2
  · simp only [hs, and_true, ite_true, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, smul_smul,
      ← Finset.sum_smul, Complex.ofReal_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp only [hs, and_false, ite_false, smul_zero, Finset.sum_const_zero]

theorem pot_mult_comm (i j : Space) (α : Spin) (r s : Spin × C) :
    Commute (pot G f x α r) (mult G x i j α s) := by
  unfold pot mult
  refine Commute.sum_left _ _ _ fun b _ => Commute.sum_left _ _ _ fun c _ => Commute.sum_left _ _ _ fun k _ =>
    Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun m _ => ?_
  exact (Commute.mul_left (h.xx k b m s.2) (h.xx l c m s.2)).smul_left _ |>.smul_right _

omit [Fintype C] in
theorem kin_t (α : Spin) (r s : Spin × C) : Commute (kin G p α r) (t s.1 s.2) :=
  Commute.sum_left _ _ _ fun k _ => Commute.smul_left (h.pt k r.2 s.1 s.2) _

omit [Fintype C] in
theorem mult_t (i j : Space) (α : Spin) (r s : Spin × C) : Commute (mult G x i j α r) (t s.1 s.2) :=
  Commute.sum_left _ _ _ fun k _ => Commute.smul_left (h.xt k r.2 s.1 s.2) _

theorem pot_t (α : Spin) (r s : Spin × C) : Commute (pot G f x α r) (t s.1 s.2) :=
  Commute.sum_left _ _ _ fun b _ => Commute.sum_left _ _ _ fun c _ => Commute.sum_left _ _ _ fun k _ =>
    Commute.sum_left _ _ _ fun l _ => Commute.smul_left (Commute.mul_left (h.xt k b s.1 s.2) (h.xt l c s.1 s.2)) _

/-- **The rotation generator is a sum of anticommutators.** -/
theorem rotation_eq_anticommutators {i j : Space} (hij : i ≠ j) :
    ∑ α, (Q G f x p t α * Lam G x t i j α + Lam G x t i j α * Q G f x p t α) = J G x p t i j := by
  have hc : ∀ r s : Spin × C, t r.1 r.2 * t s.1 s.2 + t s.1 s.2 * t r.1 r.2 = if r = s then 1 else 0 := fun r s => by
    rw [h.car]; simp only [Prod.ext_iff]
  have e : ∀ α, Q G f x p t α * Lam G x t i j α + Lam G x t i j α * Q G f x p t α =
      ∑ s, mult G x i j α s * kin G p α s + ∑ s, mult G x i j α s * pot G f x α s + ∑ r : Spin × C, ∑ s : Spin × C,
        t r.1 r.2 * t s.1 s.2 * (kin G p α r * mult G x i j α s - mult G x i j α s * kin G p α r) := fun α => by
    unfold Q Lam
    rw [linear_anti (fun s : Spin × C => t s.1 s.2) (fun s => kin G p α s + pot G f x α s) (mult G x i j α) hc
      (fun r s => (kin_t h α r s).add_left (pot_t h α r s)) (mult_t h i j α)]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [(pot_mult_comm (f := f) h i j α r s).eq]
    noncomm_ring
  simp only [e, Finset.sum_add_distrib, mult_kin h hij, mult_pot h, add_zero]
  unfold J
  rw [sub_eq_add_neg]
  congr 1
  simp only [kin_mult_comm h, Fintype.sum_prod_type, mul_ite, mul_smul_comm, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hk : ∀ β β', ∑ α, ∑ k, G k α β * multiplier G i j k α β' = 1 / 4 * (G i * G j) β β' := fun β β' => by
    have hc := congrFun (congrFun (contraction G h.cliff hij) β) β'
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hc
    rw [← hc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply]
    exact Finset.sum_congr rfl fun α _ => by rw [(h.sym k).apply β α]
  have e2 : ∀ β a β', ∑ α, (-Complex.I * ((∑ k, G k α β * multiplier G i j k α β' : ℝ) : ℂ)) • (t β a * t β' a) =
      (-(Complex.I / 4)) • ((((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)) := fun β a β' => by
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← Complex.ofReal_sum, hk, smul_smul]
    congr 1; push_cast; ring
  rw [← neg_smul, Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β' _ => e2 β a β'

end Identity

/-! ### Covariance: everything commutes with `K = J - (i/2) γ^iγ^j`. -/
section Covariance

/-- Real matrices as matrices over `A`. -/
def lift : Mat →+* Matrix Spin Spin A := ((algebraMap ℂ A).comp Complex.ofRealHom).mapMatrix
def diag' : A →+* Matrix Spin Spin A := Matrix.scalar Spin

omit [Fintype C] [DecidableEq C] in
theorem lift_diag (B : Mat) (y : A) : Commute (lift B) (diag' y) := by
  ext α β
  simp only [lift, diag', Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, map_apply]
  exact Algebra.commutes _ _

/-- `K = J - (i/2) γ^iγ^j`. -/
def K (j₀ : A) (B : Mat) : Matrix Spin Spin A := diag' j₀ - (Complex.I / 2) • lift B

/-- `y` rotates as a spatial vector. -/
def IsVector (j₀ : A) (i j : Space) (y : Space → A) : Prop :=
  ∀ k, j₀ * y k - y k * j₀ = (if k = i then Complex.I • y j else 0) - (if k = j then Complex.I • y i else 0)

/-- `γ^k y_k`. -/
def slash (G : Space → Mat) (y : Space → A) : Matrix Spin Spin A := ∑ k, lift (G k) * diag' (y k)

theorem gamma_rotation (hG : ∀ i j, G i * G j + G j * G i = (if i = j then 2 else 0) • (1 : Mat)) {i j : Space}
    (hij : i ≠ j) (k : Space) : G i * G j * G k - G k * (G i * G j) =
      (if k = j then (2 : ℝ) • G i else 0) - (if k = i then (2 : ℝ) • G j else 0) := by
  by_cases h1 : k = i
  · subst h1
    rw [ite_eq_right hij, ite_eq_left rfl, sq_pass G hG, mul_assoc, gamma_anti G hG hij.symm, mul_neg, sq_pass G hG]; module
  · by_cases h2 : k = j
    · subst h2
      rw [ite_eq_left rfl, ite_eq_right h1, mul_assoc, gamma_sq G hG, pass G hG h1, gamma_sq G hG, mul_one]; module
    · rw [ite_eq_right h1, ite_eq_right h2, pass G hG h1, gamma_anti G hG h2, mul_neg, neg_neg, mul_assoc]; module

theorem lift_smul (r : ℝ) (B : Mat) : (lift (r • B) : Matrix Spin Spin A) = (r : ℂ) • lift B := by
  ext α β
  simp only [lift, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [Algebra.smul_def]
  rfl

omit [Fintype C] [DecidableEq C] in
theorem diag_smul (c : ℂ) (y : A) : diag' (c • y) = c • diag' y := by
  ext α β
  simp only [diag', Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem slash_commute (hG : ∀ i j, G i * G j + G j * G i = (if i = j then 2 else 0) • (1 : Mat)) {i j : Space}
    (hij : i ≠ j) {j₀ : A} {y : Space → A} (hy : IsVector j₀ i j y) : Commute (K j₀ (G i * G j)) (slash G y) := by
  have e : ∀ k, K j₀ (G i * G j) * (lift (G k) * diag' (y k)) - lift (G k) * diag' (y k) * K j₀ (G i * G j) =
      (if k = i then Complex.I • (lift (G i) * diag' (y j)) + Complex.I • (lift (G j) * diag' (y i)) else 0) -
      (if k = j then Complex.I • (lift (G j) * diag' (y i)) + Complex.I • (lift (G i) * diag' (y j)) else 0) := fun k => by
    have e1 : diag' j₀ * (lift (G k) * diag' (y k)) - lift (G k) * diag' (y k) * diag' j₀ =
        lift (G k) * diag' (j₀ * y k - y k * j₀) := by
      rw [← mul_assoc, ← (lift_diag (G k) j₀).eq, map_sub, map_mul, map_mul]; noncomm_ring
    have e2 : lift (G i * G j) * (lift (G k) * diag' (y k)) - lift (G k) * diag' (y k) * lift (G i * G j) =
        lift (G i * G j * G k - G k * (G i * G j)) * diag' (y k) := by
      rw [mul_assoc (lift (G k)), ← (lift_diag (G i * G j) (y k)).eq, map_sub, map_mul lift (G i * G j) (G k),
        map_mul lift (G k) (G i * G j)]; noncomm_ring
    calc _ = (diag' j₀ * (lift (G k) * diag' (y k)) - lift (G k) * diag' (y k) * diag' j₀) -
          (Complex.I / 2) • (lift (G i * G j) * (lift (G k) * diag' (y k)) - lift (G k) * diag' (y k) * lift (G i * G j)) := by
            unfold K; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
      _ = _ := by
        rw [e1, e2, hy k, gamma_rotation hG hij k]
        by_cases h1 : k = i
        · subst h1
          simp only [ite_true, ite_eq_right hij, sub_zero, zero_sub, diag_smul, map_neg, lift_smul, neg_mul,
            smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul, sub_neg_eq_add]
          congr 2; push_cast; ring
        · by_cases h2 : k = j
          · subst h2
            simp only [ite_true, ite_eq_right h1, sub_zero, zero_sub, diag_smul, map_neg, lift_smul,
              smul_mul_assoc, mul_smul_comm, mul_neg, smul_smul]
            rw [neg_add, ← sub_eq_add_neg]
            congr 2; push_cast; ring
          · simp only [ite_eq_right h1, ite_eq_right h2, sub_zero, map_zero, mul_zero, zero_mul, smul_zero]
  have hs : K j₀ (G i * G j) * slash G y - slash G y * K j₀ (G i * G j) = 0 := by
    unfold slash
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    abel
  exact sub_eq_zero.mp hs

omit [Fintype C] [DecidableEq C] in
theorem lift_commute (j₀ : A) (B : Mat) : Commute (K j₀ B) (lift B) :=
  ((lift_diag B j₀).symm).sub_left ((Commute.refl _).smul_left _)

omit [Fintype C] [DecidableEq C] in
/-- If the matrix `Y` commutes with `K` and the column `v` rotates as a spinor, so does `Y v`. -/
theorem spinor_of_commute {j₀ : A} {B : Mat} {Y : Matrix Spin Spin A} (hY : Commute (K j₀ B) Y) {v : Spin → A}
    (hv : ∀ α, j₀ * v α - v α * j₀ = (Complex.I / 2) • ∑ β, ((B α β : ℝ) : ℂ) • v β) (α : Spin) :
    j₀ * (Y *ᵥ v) α - (Y *ᵥ v) α * j₀ = (Complex.I / 2) • ∑ β, ((B α β : ℝ) : ℂ) • (Y *ᵥ v) β := by
  have hK : ∀ (w : Spin → A) (α : Spin), (K j₀ B *ᵥ w) α = j₀ * w α - (Complex.I / 2) • ∑ β, ((B α β : ℝ) : ℂ) • w β := by
    intro w α
    have h1 : ((lift B : Matrix Spin Spin A) *ᵥ w) α = ∑ β, ((B α β : ℝ) : ℂ) • w β := by
      simp only [mulVec, dotProduct, lift, RingHom.mapMatrix_apply, map_apply]
      exact Finset.sum_congr rfl fun β _ => (Algebra.smul_def _ _).symm
    have h2 : ((diag' j₀ : Matrix Spin Spin A) *ᵥ w) α = j₀ * w α := by
      simp only [diag', Matrix.scalar_apply, mulVec_diagonal]
    rw [K, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, h1, h2]
  have h1 : K j₀ B *ᵥ v = fun α => v α * j₀ := funext fun α => by
    rw [hK, ← hv α]; abel
  have h2 : (K j₀ B *ᵥ (Y *ᵥ v)) α = (Y *ᵥ v) α * j₀ := by
    rw [mulVec_mulVec, hY.eq, ← mulVec_mulVec, h1]
    simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hK] at h2
  rw [← h2]; abel

variable (h : Relations G x p t)
include h

theorem spin_t {i j : Space} (hij : i ≠ j) (α : Spin) (b : C) :
    J G x p t i j * t α b - t α b * J G x p t i j = (Complex.I / 2) • ∑ β, (((G i * G j) α β : ℝ) : ℂ) • t β b := by
  have hL : Commute (∑ a, (x i a * p j a - x j a * p i a)) (t α b) :=
    Commute.sum_left _ _ _ fun a _ => (Commute.mul_left (h.xt i a α b) (h.pt j a α b)).sub_left
      (Commute.mul_left (h.xt j a α b) (h.pt i a α b))
  have hq : ∀ β β' a, t β a * t β' a * t α b - t α b * (t β a * t β' a) =
      (if β' = α ∧ a = b then t β a else 0) - (if α = β ∧ b = a then t β' a else 0) := fun β β' a => by
    have e1 := h.car β' a α b
    have e2 := h.car α b β a
    calc _ = t β a * (t β' a * t α b + t α b * t β' a) - (t α b * t β a + t β a * t α b) * t β' a := by noncomm_ring
      _ = _ := by rw [e1, e2]; split_ifs <;> simp
  have hskew : ∀ β, (G i * G j) β α = -(G i * G j) α β := fun β => by
    have h1 : (G i * G j)ᵀ = -(G i * G j) := by
      rw [transpose_mul, (h.sym i).eq, (h.sym j).eq, gamma_anti G h.cliff hij.symm]
    have := congrFun (congrFun h1 α) β
    rwa [transpose_apply, Matrix.neg_apply] at this
  have hS : (∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)) * t α b -
      t α b * (∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)) =
      (-2 : ℂ) • ∑ β, (((G i * G j) α β : ℝ) : ℂ) • t β b := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub, hq]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [hskew, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]
    module
  unfold J
  rw [sub_mul, mul_sub, hL.eq, smul_mul_assoc, mul_smul_comm]
  calc _ = -((Complex.I / 4) • ((∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)) * t α b -
      t α b * (∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)))) := by rw [smul_sub]; abel
    _ = _ := by rw [hS]; module

omit [DecidableEq C] h in
theorem spin_part_commute (i j : Space) {y : A} (hy : ∀ β b, Commute y (t β b)) :
    Commute ((Complex.I / 4) • ∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)) y :=
  Commute.smul_left (Commute.sum_left _ _ _ fun β _ => Commute.sum_left _ _ _ fun β' _ => Commute.sum_left _ _ _ fun a _ =>
    Commute.smul_left (Commute.mul_left (hy β a).symm (hy β' a).symm) _) _

theorem x_vector (i j : Space) (b : C) : IsVector (J G x p t i j) i j (fun k => x k b) := fun k => by
  change J G x p t i j * x k b - x k b * J G x p t i j =
    (if k = i then Complex.I • x j b else 0) - (if k = j then Complex.I • x i b else 0)
  have hs := (spin_part_commute (G := G) (t := t) i j (y := x k b) fun β c => h.xt k b β c).eq
  have hq : ∀ a, (x i a * p j a - x j a * p i a) * x k b - x k b * (x i a * p j a - x j a * p i a) =
      (if a = b then (if k = i then Complex.I • x j a else 0) else 0) -
        (if a = b then (if k = j then Complex.I • x i a else 0) else 0) := fun a => by
    calc _ = x i a * (p j a * x k b - x k b * p j a) - x j a * (p i a * x k b - x k b * p i a) +
          (x i a * x k b - x k b * x i a) * p j a - (x j a * x k b - x k b * x j a) * p i a := by noncomm_ring
      _ = _ := by
        rw [h.px, h.px, h.xx i a k b, h.xx j a k b]
        simp only [eq_comm (a := j) (b := k), eq_comm (a := i) (b := k)]
        simp only [sub_self, zero_mul, add_zero, sub_zero]
        split_ifs <;> first
          | (exfalso; tauto)
          | (simp only [mul_smul_comm, mul_one, mul_zero]; try module)
  unfold J
  rw [sub_mul, mul_sub, hs]
  calc _ = (∑ a, (x i a * p j a - x j a * p i a)) * x k b - x k b * ∑ a, (x i a * p j a - x j a * p i a) := by abel
    _ = _ := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [hq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem p_vector (i j : Space) (b : C) : IsVector (J G x p t i j) i j (fun k => p k b) := fun k => by
  change J G x p t i j * p k b - p k b * J G x p t i j =
    (if k = i then Complex.I • p j b else 0) - (if k = j then Complex.I • p i b else 0)
  have hs := (spin_part_commute (G := G) (t := t) i j (y := p k b) fun β c => h.pt k b β c).eq
  have hq : ∀ a, (x i a * p j a - x j a * p i a) * p k b - p k b * (x i a * p j a - x j a * p i a) =
      (if b = a then (if k = i then Complex.I • p j a else 0) else 0) -
        (if b = a then (if k = j then Complex.I • p i a else 0) else 0) := fun a => by
    calc _ = -(p k b * x i a - x i a * p k b) * p j a + (p k b * x j a - x j a * p k b) * p i a +
          x i a * (p j a * p k b - p k b * p j a) - x j a * (p i a * p k b - p k b * p i a) := by noncomm_ring
      _ = _ := by
        rw [h.px, h.px, h.pp j a k b, h.pp i a k b]
        simp only [sub_self, mul_zero, add_zero, sub_zero]
        split_ifs <;> first
          | (exfalso; tauto)
          | (simp only [smul_mul_assoc, one_mul, zero_mul, neg_mul, neg_zero]; try module)
  unfold J
  rw [sub_mul, mul_sub, hs]
  calc _ = (∑ a, (x i a * p j a - x j a * p i a)) * p k b - p k b * ∑ a, (x i a * p j a - x j a * p i a) := by abel
    _ = _ := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [hq, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit h [Fintype C] [DecidableEq C] in
theorem lift_diag_apply (B : Mat) (y : A) (α β : Spin) : (lift B * diag' y : Matrix Spin Spin A) α β = ((B α β : ℝ) : ℂ) • y := by
  simp only [lift, diag', Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.mul_diagonal, map_apply]
  exact (Algebra.smul_def _ _).symm

omit h [Fintype C] [DecidableEq C] in
theorem slash_mul_apply (y z : Space → A) (α β : Spin) : (slash G y * slash G z) α β =
    ∑ k, ∑ l, (((G k * G l) α β : ℝ) : ℂ) • (y k * z l) := by
  have e : ∀ k l, lift (G k) * diag' (y k) * (lift (G l) * diag' (z l)) = lift (G k * G l) * diag' (y k * z l) := fun k l => by
    rw [mul_assoc, ← mul_assoc (diag' (y k)), ← (lift_diag (G l) (y k)).eq, mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  unfold slash
  simp only [Finset.sum_mul_sum, e, Matrix.sum_apply, lift_diag_apply]

/-- Matrix of the charge in colour `a`. -/
def chargeMatrix (G : Space → Mat) (f : C → C → C → ℝ) (x p : Space → C → A) (a : C) : Matrix Spin Spin A :=
  slash G (fun k => p k a) + ∑ b, ∑ c, ((1 / 4 * f a b c : ℝ) : ℂ) •
    (slash G (fun k => x k b) * slash G (fun k => x k c) - slash G (fun k => x k c) * slash G (fun k => x k b))

theorem chargeMatrix_apply (a : C) (α β : Spin) :
    chargeMatrix G f x p a α β = kin G p α (β, a) + pot G f x α (β, a) := by
  have e1 : slash G (fun k => p k a) α β = kin G p α (β, a) := by
    simp only [slash, Matrix.sum_apply, lift_diag_apply, kin]
  have e2 : ∀ b c, (slash G (fun k => x k b) * slash G (fun k => x k c) -
      slash G (fun k => x k c) * slash G (fun k => x k b)) α β =
      ∑ k, ∑ l, ((2 * gammaTwo G k l α β : ℝ) : ℂ) • (x k b * x l c) := fun b c => by
    rw [Matrix.sub_apply, slash_mul_apply, slash_mul_apply,
      Finset.sum_comm (f := fun k l => (((G k * G l) α β : ℝ) : ℂ) • (x k c * x l b)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.xx l c k b, ← sub_smul]
    congr 1
    simp only [gammaTwo, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  rw [chargeMatrix, Matrix.add_apply, e1]
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, e2, pot, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  congr 1; push_cast; ring

theorem chargeMatrix_commute {i j : Space} (hij : i ≠ j) (a : C) :
    Commute (K (J G x p t i j) (G i * G j)) (chargeMatrix G f x p a) := by
  have hx : ∀ b, Commute (K (J G x p t i j) (G i * G j)) (slash G fun k => x k b) := fun b =>
    slash_commute h.cliff hij (x_vector h i j b)
  exact (slash_commute h.cliff hij (p_vector h i j a)).add_right
    (Commute.sum_right _ _ _ fun b _ => Commute.sum_right _ _ _ fun c _ =>
      (((hx b).mul_right (hx c)).sub_right ((hx c).mul_right (hx b))).smul_right _)

/-- A spinor built colour by colour. -/
theorem colour_sum_spinor {i j : Space} (hij : i ≠ j) (Y : C → Matrix Spin Spin A)
    (hY : ∀ a, Commute (K (J G x p t i j) (G i * G j)) (Y a)) {q : Spin → A}
    (hq : ∀ α, q α = ∑ a, (Y a *ᵥ fun β => t β a) α) (α : Spin) :
    J G x p t i j * q α - q α * J G x p t i j = (Complex.I / 2) • ∑ β, (((G i * G j) α β : ℝ) : ℂ) • q β := by
  simp only [hq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spinor_of_commute (hY a) (fun α => spin_t h hij α a) α, Finset.smul_sum]

/-- **`[J, Q_α] = (i/2) Σ (γ^iγ^j)_{αβ} Q_β`**, potential term included. -/
theorem rotation_charge {i j : Space} (hij : i ≠ j) (α : Spin) :
    J G x p t i j * Q G f x p t α - Q G f x p t α * J G x p t i j =
      (Complex.I / 2) • ∑ β, (((G i * G j) α β : ℝ) : ℂ) • Q G f x p t β := by
  refine colour_sum_spinor h hij (chargeMatrix G f x p) (chargeMatrix_commute h hij) (fun α => ?_) α
  simp only [Q, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mulVec, dotProduct, chargeMatrix_apply h]
  exact Finset.sum_congr rfl fun β _ => ((kin_t h α (β, a) (β, a)).add_left (pot_t h α (β, a) (β, a))).eq.symm

theorem multMatrix_commute {i j : Space} (hij : i ≠ j) (a : C) :
    Commute (K (J G x p t i j) (G i * G j)) (∑ m, lift (multiplier G i j m) * diag' (x m a)) := by
  have hx := slash_commute h.cliff hij (x_vector h i j a)
  have hG := lift_commute (J G x p t i j) (G i * G j)
  have e : ∑ m, lift (multiplier G i j m) * diag' (x m a) = ((9 / 224 : ℝ) : ℂ) • (slash G (fun k => x k a) * lift (G i * G j)) -
      ((5 / 224 : ℝ) : ℂ) • (lift (G i * G j) * slash G (fun k => x k a)) := by
    unfold slash
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [multiplier, map_sub, lift_smul, lift_smul, sub_mul, smul_mul_assoc, smul_mul_assoc, map_mul lift (G m),
      map_mul lift (G i * G j) (G m), mul_assoc (lift (G m)), (lift_diag (G i * G j) (x m a)).eq]
    simp only [mul_assoc]
  rw [e]
  exact ((hx.mul_right hG).smul_right _).sub_right ((hG.mul_right hx).smul_right _)

/-- **`[J, Λ_α] = (i/2) Σ (γ^iγ^j)_{αβ} Λ_β`**, the same coefficients. -/
theorem rotation_multiplier {i j : Space} (hij : i ≠ j) (α : Spin) :
    J G x p t i j * Lam G x t i j α - Lam G x t i j α * J G x p t i j =
      (Complex.I / 2) • ∑ β, (((G i * G j) α β : ℝ) : ℂ) • Lam G x t i j β := by
  refine colour_sum_spinor h hij _ (multMatrix_commute h hij) (fun α => ?_) α
  simp only [Lam, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mulVec, dotProduct, Matrix.sum_apply, lift_diag_apply]
  exact Finset.sum_congr rfl fun β _ => (mult_t h i j α (β, a) (β, a)).eq.symm

end Covariance

/-! ### Applied forms, for operators on a vector space. -/
section Applied
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `(i/2) Σ_β B_{αβ} v_β`: how a spinor with components `v` rotates. Named so that concrete smooth cores need not
unfold the scalar action. -/
def spinorCombination (B : Mat) (v : Spin → V) (α : Spin) : V := (Complex.I / 2) • ∑ β, ((B α β : ℝ) : ℂ) • v β

theorem eval_commutator {T : Module.End ℂ V} {q : Spin → Module.End ℂ V} {B : Mat} {α : Spin}
    (h : T * q α - q α * T = (Complex.I / 2) • ∑ β, ((B α β : ℝ) : ℂ) • q β) (v : V) :
    T (q α v) = q α (T v) + spinorCombination B (fun β => q β v) α := by
  unfold spinorCombination
  have := congrArg (fun S : Module.End ℂ V => S v) h
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply] at this
  rw [← this]; abel

theorem eval_sum {T : Module.End ℂ V} {q l : Spin → Module.End ℂ V} (h : ∑ α, (q α * l α + l α * q α) = T) (v : V) :
    ∑ α, (q α (l α v) + l α (q α v)) = T v := by
  have := congrArg (fun S : Module.End ℂ V => S v) h
  simpa only [LinearMap.sum_apply, LinearMap.add_apply, Module.End.mul_apply] using this
end Applied

#print axioms rotation_eq_anticommutators
#print axioms rotation_charge
#print axioms rotation_multiplier

end
end FCP.RotationAlgebra
