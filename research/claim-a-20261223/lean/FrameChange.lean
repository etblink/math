import GeneratorRelations

/-! LOCAL CANDIDATE, not qualified. The canonical relations in a rotated frame.

`S` is an orthogonal matrix of axes, `R` an orthogonal matrix of colours. Replace the gamma matrices by `Σ S_kj γ_j`, the coordinates and
momenta by `Σ S_kj R_ab x_jb`, and the Majoranas by `Σ R_ab θ_βb`. All canonical relations persist, with the spinor index untouched, and the
rotation generators become `Σ S_ki S_lj J_ij`. So whatever is proved from the relations holds in every frame; no action of the
rotation group on functions or on the Fock space is needed. Finite algebra. -/
set_option autoImplicit false

namespace FCP.FrameChange
noncomputable section
open Matrix OAI.BFSSGamma FCP.RotationMultiplier FCP.RotationAlgebra FCP.GeneratorRelations

variable {A C : Type*} [Ring A] [Algebra ℂ A] [Fintype C] [DecidableEq C]
variable {G : Space → Mat} {x p : Space → C → A} {t : Spin → C → A}

def gammaS (S : Matrix Space Space ℝ) (G : Space → Mat) (k : Space) : Mat := ∑ j, S k j • G j
def vecS (S : Matrix Space Space ℝ) (y : Space → C → A) (k : Space) (a : C) : A := ∑ j, ((S k j : ℝ) : ℂ) • y j a
def vecR (R : Matrix C C ℝ) (y : Space → C → A) (k : Space) (a : C) : A := ∑ b, ((R a b : ℝ) : ℂ) • y k b
def majR (R : Matrix C C ℝ) (t : Spin → C → A) (β : Spin) (a : C) : A := ∑ b, ((R a b : ℝ) : ℂ) • t β b

theorem row {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S * Sᵀ = 1) (k l : n) :
    ∑ j, S k j * S l j = if k = l then 1 else 0 := by
  have h := congrFun (congrFun hS k) l
  rwa [mul_apply, one_apply] at h

theorem rowC {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S * Sᵀ = 1) (k l : n) :
    ∑ j, ((S k j : ℝ) : ℂ) * ((S l j : ℝ) : ℂ) = if k = l then 1 else 0 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (row hS k l)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
  rw [h]; split_ifs <;> simp

omit [DecidableEq C] [Fintype C] in
theorem sum_commute {ι κ : Type*} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) (y : ι → A) (z : κ → A) (h : ∀ i j, y i * z j = z j * y i) :
    (∑ i, u i • y i) * (∑ j, v j • z j) = (∑ j, v j • z j) * (∑ i, u i • y i) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h, mul_comm]

omit [DecidableEq C] [Fintype C] in
/-- `[Σ u_i y_i, Σ v_j z_j]_± = c Σ u_i v_i` if `[y_i, z_j]_± = c δ_ij`; `s = ±1`. -/
theorem sum_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (s c : ℂ) (u v : ι → ℂ) (y z : ι → A)
    (h : ∀ i j, y i * z j + s • (z j * y i) = if i = j then c • 1 else 0) :
    (∑ i, u i • y i) * (∑ j, v j • z j) + s • ((∑ j, v j • z j) * (∑ i, u i • y i)) = (c * ∑ i, u i * v i) • 1 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i => v j • z j * u i • y i), Finset.smul_sum, ← Finset.sum_add_distrib]
  have e : ∀ i j, u i • y i * v j • z j + s • (v j • z j * u i • y i) = if i = j then (c * (u i * v i)) • (1 : A) else 0 := fun i j => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v j), smul_comm s, ← smul_add, h]
    split_ifs with hij
    · rw [hij, smul_smul, mul_comm]
    · exact smul_zero _
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, Finset.mul_sum]

omit [Fintype C] in
/-- **The relations in a rotated spatial frame.** -/
theorem relations_space (h : Relations G x p t) {S : Matrix Space Space ℝ} (hS : S * Sᵀ = 1) :
    Relations (gammaS S G) (vecS S x) (vecS S p) t where
  sym k := by
    change (gammaS S G k)ᵀ = _
    simp only [gammaS, transpose_sum, transpose_smul, (h.sym _).eq]
  cliff i j := by
    have e : ∀ a b, (S i a • G a) * (S j b • G b) + (S j b • G b) * (S i a • G a) = if a = b then (2 * (S i a * S j a)) • (1 : Mat) else 0 :=
      fun a b => by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (S j b), ← smul_add, h.cliff]
        split_ifs with hab
        · rw [hab, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]; norm_num
        · rw [zero_smul, smul_zero]
    unfold gammaS
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun b a => S j b • G b * S i a • G a), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_smul, ← Finset.mul_sum, row hS]
    split_ifs
    · rw [mul_one, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
    · rw [mul_zero, zero_smul, zero_smul]
  xx k a m b := sum_commute _ _ _ _ fun i j => h.xx i a j b
  pp k a m b := sum_commute _ _ _ _ fun i j => h.pp i a j b
  px k a m b := by
    by_cases hab : a = b
    · subst hab
      have k1 := sum_bracket (-1) (-Complex.I) (fun j => ((S k j : ℝ) : ℂ)) (fun j => ((S m j : ℝ) : ℂ)) (fun j => p j a) (fun j => x j a)
        (fun i j => by rw [neg_one_smul, ← sub_eq_add_neg, h.px]; simp only [and_true])
      rw [neg_one_smul, ← sub_eq_add_neg, rowC hS] at k1
      refine k1.trans ?_
      simp only [and_true]
      split_ifs <;> simp
    · rw [ite_eq_right fun q => hab q.2, sub_eq_zero]
      refine sum_commute _ _ _ _ fun i j => ?_
      have h1 := h.px i a j b
      rwa [ite_eq_right fun q => hab q.2, sub_eq_zero] at h1
  xt k a β b := by
    unfold vecS; rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_smul_comm, h.xt]
  pt k a β b := by
    unfold vecS; rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_smul_comm, h.pt]
  car := h.car

/-- **The relations in a rotated colour frame.** -/
theorem relations_colour (h : Relations G x p t) {R : Matrix C C ℝ} (hR : R * Rᵀ = 1) :
    Relations G (vecR R x) (vecR R p) (majR R t) where
  sym := h.sym
  cliff := h.cliff
  xx k a m b := sum_commute _ _ _ _ fun i j => h.xx k i m j
  pp k a m b := sum_commute _ _ _ _ fun i j => h.pp k i m j
  px k a m b := by
    by_cases hkm : k = m
    · subst hkm
      have k1 := sum_bracket (-1) (-Complex.I) (fun j => ((R a j : ℝ) : ℂ)) (fun j => ((R b j : ℝ) : ℂ)) (fun j => p k j) (fun j => x k j)
        (fun i j => by rw [neg_one_smul, ← sub_eq_add_neg, h.px]; simp only [true_and])
      rw [neg_one_smul, ← sub_eq_add_neg, rowC hR] at k1
      refine k1.trans ?_
      simp only [true_and]
      split_ifs <;> simp
    · rw [ite_eq_right fun q => hkm q.1, sub_eq_zero]
      refine sum_commute _ _ _ _ fun i j => ?_
      have h1 := h.px k i m j
      rwa [ite_eq_right fun q => hkm q.1, sub_eq_zero] at h1
  xt k a β b := sum_commute _ _ _ _ fun i j => h.xt k i β j
  pt k a β b := sum_commute _ _ _ _ fun i j => h.pt k i β j
  car α a β b := by
    by_cases hab : α = β
    · subst hab
      have k1 := sum_bracket 1 1 (fun j => ((R a j : ℝ) : ℂ)) (fun j => ((R b j : ℝ) : ℂ)) (fun j => t α j) (fun j => t α j)
        (fun i j => by rw [one_smul, h.car, one_smul]; simp only [true_and])
      rw [one_smul, rowC hR] at k1
      refine k1.trans ?_
      simp only [true_and]
      split_ifs <;> simp
    · rw [ite_eq_right fun q => hab q.1]
      have k1 := sum_commute (fun j => ((R a j : ℝ) : ℂ)) (fun j => -((R b j : ℝ) : ℂ)) (fun j => t α j) (fun j => t β j)
      have h1 : ∀ i j, t α i * t β j = -(t β j * t α i) := fun i j => by
        have h2 := h.car α i β j
        rw [ite_eq_right fun q => hab q.1] at h2
        exact eq_neg_of_add_eq_zero_left h2
      clear k1
      unfold majR
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i => ((R b j : ℝ) : ℂ) • t β j * ((R a i : ℝ) : ℂ) • t α i),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((R b j : ℝ) : ℂ), ← smul_add, h1, neg_add_cancel, smul_zero]

/-! ### The generators. -/

/-- `Σ S_ki S_lj J_ij`. -/
def genS (S : Matrix Space Space ℝ) (J : Space → Space → A) (k l : Space) : A := ∑ i, ∑ j, ((S k i * S l j : ℝ) : ℂ) • J i j

omit [DecidableEq C] in
theorem gen_space (S : Matrix Space Space ℝ) (k l : Space) :
    gen (gammaS S G) (vecS S x) (vecS S p) t k l = genS S (gen G x p t) k l := by
  have ho : orb (vecS S x) (vecS S p) k l = genS S (orb x p) k l := by
    have e : ∀ a, vecS S x k a * vecS S p l a - vecS S x l a * vecS S p k a =
        ∑ i, ∑ j, ((S k i * S l j : ℝ) : ℂ) • (x i a * p j a - x j a * p i a) := fun a => by
      unfold vecS
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i => ((S l j : ℝ) : ℂ) • x j a * ((S k i : ℝ) : ℂ) • p i a),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((S l j : ℝ) : ℂ), ← smul_sub, Complex.ofReal_mul]
    unfold orb genS
    simp only [e, Finset.smul_sum]
    exact (move (fun i j a => ((S k i * S l j : ℝ) : ℂ) • (x i a * p j a - x j a * p i a))).symm
  have hg : gammaTwo (gammaS S G) k l = ∑ i, ∑ j, (S k i * S l j) • gammaTwo G i j := by
    unfold gammaTwo gammaS
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i => S l j • G j * S k i • G i), ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (S l j), ← smul_sub, smul_comm]
  have hb : ∑ a, bilin t a a (gammaTwo (gammaS S G) k l) = genS S (fun i j => ∑ a, bilin t a a (gammaTwo G i j)) k l := by
    unfold genS
    simp only [hg, map_sum, map_smul, Finset.smul_sum]
    refine (move (fun i j a => (S k i * S l j) • bilin t a a (gammaTwo G i j))).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => (Complex.coe_smul _ _).symm
  unfold gen
  rw [ho, hb]
  unfold genS
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _

theorem colour_sum {R : Matrix C C ℝ} (hR : R * Rᵀ = 1) (u v : C → A) :
    ∑ a, (∑ b, ((R a b : ℝ) : ℂ) • u b) * (∑ c, ((R a c : ℝ) : ℂ) • v c) = ∑ b, u b * v b := by
  have h2 : Rᵀ * Rᵀᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hR
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ c, ∑ a, ((R a b : ℝ) : ℂ) * ((R a c : ℝ) : ℂ) = if b = c then 1 else 0 := fun c => rowC h2 b c
  simp only [e, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The generators do not see the colour frame. -/
theorem gen_colour {R : Matrix C C ℝ} (hR : R * Rᵀ = 1) (k l : Space) :
    gen G (vecR R x) (vecR R p) (majR R t) k l = gen G x p t k l := by
  have ho : orb (vecR R x) (vecR R p) k l = orb x p k l := by
    unfold orb vecR
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, colour_sum hR, colour_sum hR]
  have hb : ∀ B : Mat, ∑ a, bilin (majR R t) a a B = ∑ a, bilin t a a B := fun B => by
    have e : ∀ s : Spin → C → A, ∑ a, bilin s a a B = ∑ β, ∑ β', ((B β β' : ℝ) : ℂ) • ∑ a, s β a * s β' a := fun s => by
      simp only [Finset.smul_sum]
      exact (move (fun β β' a => ((B β β' : ℝ) : ℂ) • (s β a * s β' a))).symm
    rw [e, e]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    unfold majR
    rw [colour_sum hR]
  unfold gen
  rw [ho, hb]

#print axioms relations_space
#print axioms relations_colour
#print axioms gen_space
#print axioms gen_colour
end
end FCP.FrameChange
