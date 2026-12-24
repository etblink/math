import RotationAlgebra
import WeightRestriction

/-! LOCAL CANDIDATE, not qualified. In any complex algebra with the canonical relations:
* the generators `gen k l` (equal to `J_kl` for `k ≠ l`, zero for `k = l`) satisfy the rotation relations, spin part included;
* a frozen energy built from `Σ_{k ∈ S} y_k²` and `Σ c_AB θ_A γ^o θ_B` commutes with the rotations of axes in `S`, `o ∉ S`. -/
set_option autoImplicit false

namespace FCP.GeneratorRelations
noncomputable section
open Matrix OAI.BFSSGamma FCP.RotationMultiplier FCP.RotationAlgebra

variable {A C : Type*} [Ring A] [Algebra ℂ A] [Fintype C] [DecidableEq C]
variable {G : Space → Mat} {x p : Space → C → A} {t : Spin → C → A}

/-- `Σ B_ββ' θ_βa θ_β'b`. -/
def bilin (t : Spin → C → A) (a b : C) : Mat →ₗ[ℝ] A where
  toFun B := ∑ β, ∑ β', ((B β β' : ℝ) : ℂ) • (t β a * t β' b)
  map_add' B B' := by simp only [Matrix.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' r B := by
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]
    rfl

theorem bilin_commutator (h : Relations G x p t) {i j : Space} (hij : i ≠ j) (a b : C) (B : Mat) :
    J G x p t i j * bilin t a b B - bilin t a b B * J G x p t i j =
      (Complex.I / 2) • bilin t a b (B * (G i * G j) - G i * G j * B) := by
  have hskew : ∀ α β, (G i * G j) β α = -(G i * G j) α β := fun α β => by
    have h1 : (G i * G j)ᵀ = -(G i * G j) := by
      rw [transpose_mul, (h.sym i).eq, (h.sym j).eq, gamma_anti G h.cliff hij.symm]
    exact congrFun (congrFun h1 α) β
  have e : ∀ β β', J G x p t i j * (t β a * t β' b) - t β a * t β' b * J G x p t i j =
      (Complex.I / 2) • (∑ δ, (((G i * G j) β δ : ℝ) : ℂ) • (t δ a * t β' b) + ∑ δ, (((G i * G j) β' δ : ℝ) : ℂ) • (t β a * t δ b)) :=
    fun β β' => by
      calc _ = (J G x p t i j * t β a - t β a * J G x p t i j) * t β' b + t β a * (J G x p t i j * t β' b - t β' b * J G x p t i j) := by
            noncomm_ring
        _ = _ := by
            rw [spin_t h hij, spin_t h hij, smul_mul_assoc, mul_smul_comm, ← smul_add, Finset.sum_mul, Finset.mul_sum]
            simp only [smul_mul_assoc, mul_smul_comm]
  change J G x p t i j * (∑ β, ∑ β', ((B β β' : ℝ) : ℂ) • (t β a * t β' b)) - (∑ β, ∑ β', ((B β β' : ℝ) : ℂ) • (t β a * t β' b)) * _ =
    (Complex.I / 2) • ∑ β, ∑ β', (((B * (G i * G j) - G i * G j * B) β β' : ℝ) : ℂ) • (t β a * t β' b)
  have l1 : J G x p t i j * (∑ β, ∑ β', ((B β β' : ℝ) : ℂ) • (t β a * t β' b)) - (∑ β, ∑ β', ((B β β' : ℝ) : ℂ) • (t β a * t β' b)) *
      J G x p t i j = (Complex.I / 2) • (∑ β, ∑ β', ∑ δ, ((B β β' * (G i * G j) β δ : ℝ) : ℂ) • (t δ a * t β' b) +
        ∑ β, ∑ β', ∑ δ, ((B β β' * (G i * G j) β' δ : ℝ) : ℂ) • (t β a * t δ b)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub, e]
    simp only [← Finset.sum_add_distrib, Finset.smul_sum, smul_add, smul_smul, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun δ _ => ?_
    congr 2 <;> ring
  rw [l1]
  congr 1
  have r1 : ∑ β, ∑ β', ∑ δ, ((B β β' * (G i * G j) β δ : ℝ) : ℂ) • (t δ a * t β' b) =
      ∑ δ, ∑ β', ((-(G i * G j * B) δ β' : ℝ) : ℂ) • (t δ a * t β' b) := by
    rw [move]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, mul_apply, ← Finset.sum_neg_distrib]
    congr 2
    exact Finset.sum_congr rfl fun β _ => by rw [hskew δ β]; ring
  have r2 : ∑ β, ∑ β', ∑ δ, ((B β β' * (G i * G j) β' δ : ℝ) : ℂ) • (t β a * t δ b) =
      ∑ β, ∑ δ, (((B * (G i * G j)) β δ : ℝ) : ℂ) • (t β a * t δ b) := by
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, mul_apply]
  rw [r1, r2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β' _ => ?_
  rw [← add_smul, ← Complex.ofReal_add, Matrix.sub_apply]
  congr 2
  ring

/-- `x_k · p_l - x_l · p_k`. -/
def orb (x p : Space → C → A) (k l : Space) : A := ∑ a, (x k a * p l a - x l a * p k a)

/-- The generators, zero on the diagonal. -/
def gen (G : Space → Mat) (x p : Space → C → A) (t : Spin → C → A) (k l : Space) : A :=
  orb x p k l - (Complex.I / 4) • ∑ a, bilin t a a (gammaTwo G k l)

omit [DecidableEq C] in
theorem gen_anti (k l : Space) : gen G x p t l k = -gen G x p t k l := by
  have h1 : orb x p l k = -orb x p k l := by
    simp only [orb, ← Finset.sum_neg_distrib, neg_sub]
  have h2 : gammaTwo G l k = -gammaTwo G k l := by unfold gammaTwo; module
  simp only [gen, h1, h2, map_neg, Finset.sum_neg_distrib, smul_neg]
  abel

theorem gammaTwo_eq (hG : ∀ i j, G i * G j + G j * G i = (if i = j then 2 else 0) • (1 : Mat)) {k l : Space} (h : k ≠ l) :
    gammaTwo G k l = G k * G l := by
  unfold gammaTwo
  rw [gamma_anti G hG h.symm]
  module

theorem gen_eq (h : Relations G x p t) {k l : Space} (hkl : k ≠ l) : gen G x p t k l = J G x p t k l := by
  unfold gen FCP.RotationAlgebra.J orb
  rw [gammaTwo_eq h.cliff hkl]
  congr 2
  change ∑ a, ∑ β, ∑ β', (((G k * G l) β β' : ℝ) : ℂ) • (t β a * t β' a) = _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_comm

theorem orb_commutator (h : Relations G x p t) (i j k l : Space) :
    J G x p t i j * orb x p k l - orb x p k l * J G x p t i j =
      (-Complex.I) • ((if j = k then orb x p i l else 0) - (if i = k then orb x p j l else 0) - (if j = l then orb x p i k else 0) +
        (if i = l then orb x p j k else 0)) := by
  have e : ∀ a, J G x p t i j * (x k a * p l a - x l a * p k a) - (x k a * p l a - x l a * p k a) * J G x p t i j =
      (-Complex.I) • ((if j = k then (x i a * p l a - x l a * p i a) else 0) - (if i = k then (x j a * p l a - x l a * p j a) else 0) -
        (if j = l then (x i a * p k a - x k a * p i a) else 0) + (if i = l then (x j a * p k a - x k a * p j a) else 0)) := fun a => by
    have vx := x_vector h i j a
    have vp := p_vector h i j a
    calc _ = (J G x p t i j * x k a - x k a * J G x p t i j) * p l a + x k a * (J G x p t i j * p l a - p l a * J G x p t i j) -
          ((J G x p t i j * x l a - x l a * J G x p t i j) * p k a + x l a * (J G x p t i j * p k a - p k a * J G x p t i j)) := by noncomm_ring
      _ = _ := by
          rw [vx k, vx l, vp k, vp l]
          simp only [eq_comm (a := j) (b := k), eq_comm (a := i) (b := k), eq_comm (a := j) (b := l), eq_comm (a := i) (b := l)]
          split_ifs <;> simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, zero_mul, mul_zero] <;> module
  unfold orb
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [e, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  split_ifs <;> simp

theorem gammaTwo_commutator (hG : ∀ i j, G i * G j + G j * G i = (if i = j then 2 else 0) • (1 : Mat)) {i j : Space} (hij : i ≠ j)
    (k l : Space) : gammaTwo G k l * (G i * G j) - G i * G j * gammaTwo G k l =
      (-2 : ℝ) • ((if j = k then gammaTwo G i l else 0) - (if i = k then gammaTwo G j l else 0) - (if j = l then gammaTwo G i k else 0) +
        (if i = l then gammaTwo G j k else 0)) := by
  have r := gamma_rotation hG hij
  have e : gammaTwo G k l * (G i * G j) - G i * G j * gammaTwo G k l = -((1 / 2 : ℝ) •
      ((G i * G j * G k - G k * (G i * G j)) * G l + G k * (G i * G j * G l - G l * (G i * G j)) -
        ((G i * G j * G l - G l * (G i * G j)) * G k + G l * (G i * G j * G k - G k * (G i * G j))))) := by
    unfold gammaTwo
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_neg]
    congr 1
    noncomm_ring
  rw [e, r k, r l]
  simp only [eq_comm (a := j) (b := k), eq_comm (a := i) (b := k), eq_comm (a := j) (b := l), eq_comm (a := i) (b := l)]
  unfold gammaTwo
  split_ifs <;> simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, zero_mul, mul_zero] <;> module

/-- `[J_ij, J_kl]` for `i ≠ j`. -/
theorem gen_commutator_ne (h : Relations G x p t) {i j : Space} (hij : i ≠ j) (k l : Space) :
    J G x p t i j * gen G x p t k l - gen G x p t k l * J G x p t i j =
      (-Complex.I) • ((if j = k then gen G x p t i l else 0) - (if i = k then gen G x p t j l else 0) -
        (if j = l then gen G x p t i k else 0) + (if i = l then gen G x p t j k else 0)) := by
  have s : J G x p t i j * (∑ a, bilin t a a (gammaTwo G k l)) - (∑ a, bilin t a a (gammaTwo G k l)) * J G x p t i j =
      (-Complex.I) • ((if j = k then ∑ a, bilin t a a (gammaTwo G i l) else 0) - (if i = k then ∑ a, bilin t a a (gammaTwo G j l) else 0) -
        (if j = l then ∑ a, bilin t a a (gammaTwo G i k) else 0) + (if i = l then ∑ a, bilin t a a (gammaTwo G j k) else 0)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [bilin_commutator h hij, gammaTwo_commutator h.cliff hij, map_smul, map_add, map_sub, ← Finset.smul_sum]
    have c : ∀ y : A, (Complex.I / 2) • ((-2 : ℝ) • y) = (-Complex.I) • y := fun y => by
      rw [show ((-2 : ℝ) • y) = ((-2 : ℂ) • y) by rw [← Complex.coe_smul]; norm_num, smul_smul]
      congr 1; ring
    rw [c]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    split_ifs <;> simp
  calc _ = (J G x p t i j * orb x p k l - orb x p k l * J G x p t i j) - (Complex.I / 4) •
        (J G x p t i j * (∑ a, bilin t a a (gammaTwo G k l)) - (∑ a, bilin t a a (gammaTwo G k l)) * J G x p t i j) := by
        unfold gen
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = _ := by
        rw [orb_commutator h, s]
        unfold gen
        split_ifs <;> module

/-! ### The frozen energy. -/

/-- `Σ_{k ∈ S} y_k²` commutes with rotations of two axes in `S`. -/
theorem square_commute {j₀ : A} {i j : Space} {y : Space → A} (hy : IsVector j₀ i j y) (S : Finset Space) (hi : i ∈ S) (hj : j ∈ S) :
    j₀ * (∑ k ∈ S, y k * y k) - (∑ k ∈ S, y k * y k) * j₀ = 0 := by
  have e : ∀ k, j₀ * (y k * y k) - y k * y k * j₀ =
      (if k = i then Complex.I • (y j * y i + y i * y j) else 0) - (if k = j then Complex.I • (y i * y j + y j * y i) else 0) := fun k => by
    calc _ = (j₀ * y k - y k * j₀) * y k + y k * (j₀ * y k - y k * j₀) := by noncomm_ring
      _ = _ := by
          rw [hy k]
          split_ifs with h1 h2 h2
          · subst h1; subst h2; simp
          · subst h1; simp only [sub_zero, smul_mul_assoc, mul_smul_comm, smul_add]
          · subst h2; simp only [zero_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add]; abel
          · simp
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', hi, hj, ite_true]
  rw [add_comm (y j * y i), sub_self]

/-- `θ_a γ^o θ_b` commutes with rotations not involving `o`. -/
theorem fermion_commute (h : Relations G x p t) {o i j : Space} (hij : i ≠ j) (hi : o ≠ i) (hj : o ≠ j) (a b : C) :
    J G x p t i j * bilin t a b (G o) - bilin t a b (G o) * J G x p t i j = 0 := by
  have r := gamma_rotation h.cliff hij o
  rw [ite_eq_right hi, ite_eq_right hj, sub_zero] at r
  rw [bilin_commutator h hij, sub_eq_zero.mpr (sub_eq_zero.mp r).symm, map_zero, smul_zero]

#print axioms bilin_commutator
#print axioms gen_commutator_ne
#print axioms square_commute
#print axioms fermion_commute
end
end FCP.GeneratorRelations
