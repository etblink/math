import RotCore
namespace FCP.BMNFinite
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℝ A]
variable {ι : Type*} [DecidableEq ι]

def normal (theta : ι → A) (i : ι) : A := Real.sqrt 2 • theta i

theorem normal_CAR (theta : ι → A)
    (h : ∀ i j, theta i * theta j + theta j * theta i =
      if i = j then 1 else 0) (i j : ι) :
    normal theta i * normal theta j + normal theta j * normal theta i =
      if i = j then (2 : ℝ) • (1 : A) else 0 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [normal, smul_mul_smul_comm, hs, ← smul_add, h]
  split <;> simp

theorem normal_sq (theta : ι → A)
    (h : ∀ i j, theta i * theta j + theta j * theta i =
      if i = j then 1 else 0) (i : ι) :
    normal theta i * normal theta i = 1 := by
  have hi := normal_CAR theta h i i
  simp only at hi
  have h' : (2 : ℝ) • (normal theta i * normal theta i) =
      (2 : ℝ) • (1 : A) := by simpa [two_smul] using hi
  exact (smul_right_inj (by norm_num : (2 : ℝ) ≠ 0)).mp h'

theorem normal_swap (theta : ι → A)
    (h : ∀ i j, theta i * theta j + theta j * theta i =
      if i = j then 1 else 0) {i j : ι} (hne : i ≠ j) :
    normal theta i * normal theta j = -(normal theta j * normal theta i) := by
  have hi := normal_CAR theta h i j
  simp [hne] at hi
  exact eq_neg_of_add_eq_zero_left hi

variable (d : ι → A)

omit [Algebra ℝ A] [DecidableEq ι] in
theorem disjoint_pair_commutes (ha : ∀ i j, i ≠ j → d i*d j = -(d j*d i))
    {p q r s : ι} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    Commute (d p*d q) (d r*d s) := by
  show (d p*d q)*(d r*d s) = (d r*d s)*(d p*d q)
  calc
    _ = d p*(d q*d r)*d s := by noncomm_ring
    _ = -(d p*d r)* (d q*d s) := by rw [ha q r hqr]; noncomm_ring
    _ = (d r*d p)*(d q*d s) := by rw [ha p r hpr]; noncomm_ring
    _ = d r*d p*(d q*d s) := rfl
    _ = -(d r*d p)*(d s*d q) := by rw [ha q s hqs]; noncomm_ring
    _ = -(d r*(d p*d s)*d q) := by noncomm_ring
    _ = _ := by rw [ha p s hps]; noncomm_ring

omit [Algebra ℝ A] [DecidableEq ι] in
theorem pair_anticommute_left
    (ha : ∀ i j, i ≠ j → d i*d j = -(d j*d i)) {p q : ι} (hpq : p ≠ q) :
    (d p*d q)*d p = -(d p*(d p*d q)) := by
  rw [mul_assoc, ha q p hpq.symm, mul_neg]

omit [Algebra ℝ A] [DecidableEq ι] in
theorem pair_anticommute_right (ha : ∀ i j, i ≠ j → d i*d j = -(d j*d i))
    {p q : ι} (hpq : p ≠ q) :
    (d p*d q)*d q = -(d q*(d p*d q)) := by
  rw [← mul_assoc (d q), ha q p hpq.symm, neg_mul, neg_neg]

omit [Algebra ℝ A] [DecidableEq ι] in
theorem pair_commute_other (ha : ∀ i j, i ≠ j → d i*d j = -(d j*d i))
    {p q r : ι} (hpr : p ≠ r) (hqr : q ≠ r) :
    Commute (d p*d q) (d r) := by
  show (d p*d q)*d r = d r*(d p*d q)
  rw [mul_assoc, ha q r hqr, mul_neg, ← mul_assoc, ha p r hpr, neg_mul,
    neg_neg, mul_assoc]

variable [StarRing A] [StarModule ℝ A]
theorem star_factor (K : A) (hk : star K = -K) (t : ℝ) :
    star (factor K t) = factor K (-t) := by
  simp [factor, hk, star_smul, neg_div, Real.cos_neg, Real.sin_neg]

theorem star_action (L : List A) (hc : L.Pairwise Commute)
    (hs : ∀ K ∈ L, star K = -K) (t : ℝ) :
    star (action L t) = action L (-t) := by
  induction L with
  | nil => simp
  | cons K L ih =>
    rw [List.pairwise_cons] at hc
    rw [action_cons, star_mul, star_factor K (hs K (by simp)),
      ih hc.2 (fun J hj => hs J (by simp [hj])), action_cons]
    exact (action_commute K L hc.1 (-t) (-t)).eq.symm

theorem action_unitary (L : List A) (hc : L.Pairwise Commute)
    (hs : ∀ K ∈ L, K*K = -1) (hstar : ∀ K ∈ L, star K = -K) (t : ℝ) :
    action L t * star (action L t) = 1 ∧ star (action L t) * action L t = 1 := by
  rw [star_action L hc hstar]
  exact ⟨action_inverse L hc hs t, by simpa using action_inverse L hc hs (-t)⟩

#print axioms normal_CAR
#print axioms normal_sq
#print axioms normal_swap
#print axioms disjoint_pair_commutes
#print axioms pair_anticommute_left
#print axioms pair_anticommute_right
#print axioms pair_commute_other
#print axioms star_factor
#print axioms star_action
#print axioms action_unitary
end
end FCP.BMNFinite
