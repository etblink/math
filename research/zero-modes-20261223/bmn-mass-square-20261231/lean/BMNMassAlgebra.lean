import RotationAlgebra

/-! Mass perturbation normal ordering using the existing generic CAR
anticommutator. All coefficient expansions are in an arbitrary complex
algebra; the concrete smooth-core binding is separate. -/
set_option autoImplicit false
namespace FCP.BMNMassAlgebra
noncomputable section
open scoped BigOperators
open FCP.RotationAlgebra

variable {R I S C : Type*} [Ring R] [Algebra ℂ R]
  [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype C] [DecidableEq C]

def coefficient (x : I → C → R) (a : I → S → ℝ) (s : S × C) : R :=
  ∑ i, (a i s.1 : ℂ) • x i s.2

def field (t : S × C → R) (u : S × C → R) : R := ∑ s, t s * u s

def linearField (x : I → C → R) (a : I → S → ℝ) (t : S × C → R) : R :=
  field t (coefficient x a)

def dot (a b : S → ℝ) : ℝ := ∑ β, a β * b β

def commutator (a b : R) : R := a * b - b * a

omit [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] in
theorem coefficient_comm (x : I → C → R) (a : I → S → ℝ) (z : R)
    (hx : ∀ i c, Commute (x i c) z) (s : S × C) :
    Commute (coefficient x a s) z := by
  unfold coefficient
  exact Commute.sum_left _ _ _ fun i _ => (hx i s.2).smul_left _

omit [DecidableEq I] [DecidableEq S] [DecidableEq C] in
/-- Contract two linear coefficient fields over the spin and color label.
The order y*x on the right is important for a momentum multiplier. -/
theorem contraction (x y : I → C → R) (a b : I → S → ℝ) :
    (∑ s : S × C, coefficient y b s * coefficient x a s) =
      ∑ c, ∑ j, ∑ i, ((dot (b j) (a i) : ℝ) : ℂ) • (y j c * x i c) := by
  have he : ∀ β c, coefficient y b (β,c) * coefficient x a (β,c) =
      ∑ j, ∑ i, ((b j β * a i β : ℝ) : ℂ) • (y j c * x i c) := fun β c => by
    simp only [coefficient, Finset.sum_mul_sum, smul_mul_smul_comm, Complex.ofReal_mul]
  simp only [Fintype.sum_prod_type, he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dot, Complex.ofReal_sum, Finset.sum_smul]

omit [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] in
/-- The scalar commutator of the two position coefficients vanishes. -/
theorem position_coefficient_comm (x : I → C → R) (a b : I → S → ℝ)
    (hxx : ∀ i c j d, Commute (x i c) (x j d)) (r s : S × C) :
    Commute (coefficient x a r) (coefficient x b s) := by
  unfold coefficient
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact (hxx i r.2 j s.2).smul_left _ |>.smul_right _

omit [Fintype S] [DecidableEq S] [Fintype C] in
theorem kinetic_mass_comm (p x : I → C → R) (a b : I → S → ℝ)
    (hpx : ∀ i c j d, p i c * x j d - x j d * p i c =
      if i = j ∧ c = d then (-Complex.I) • 1 else 0)
    (r s : S × C) :
    commutator (coefficient p a r) (coefficient x b s) =
      if r.2 = s.2 then (-Complex.I * ((∑ i, a i r.1 * b i s.1 : ℝ) : ℂ)) • 1 else 0 := by
  have e : commutator (coefficient p a r) (coefficient x b s) =
      ∑ i, ∑ j, ((a i r.1 * b j s.1 : ℝ) : ℂ) •
        (p i r.2 * x j s.2 - x j s.2 * p i r.2) := by
    simp only [commutator, coefficient, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (f := fun j i => (((b j s.1 : ℝ) : ℂ) * ((a i r.1 : ℝ) : ℂ)) • (x j s.2 * p i r.2)),
      ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, Complex.ofReal_mul, smul_sub,
      mul_comm ((b _ s.1 : ℝ) : ℂ) ((a _ r.1 : ℝ) : ℂ)]
  rw [e]
  simp only [hpx]
  by_cases hc : r.2 = s.2
  · simp only [hc, and_true, ite_true, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, smul_smul, ← Finset.sum_smul, Complex.ofReal_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp [hc]

/-- Square of a linear mass field. No unbounded-operator domain is used.
This uses the CAR convention theta_i^2 = 1/2. -/
theorem mass_square (x : I → C → R) (b : I → S → ℝ) (t : S × C → R)
    (hcar : ∀ r s, t r * t s + t s * t r = if r = s then 1 else 0)
    (hxt : ∀ i c s, Commute (x i c) (t s))
    (hxx : ∀ i c j d, Commute (x i c) (x j d))
    (w : I → ℝ) (hgram : ∀ i j, dot (b j) (b i) = if i = j then w i else 0) :
    linearField x b t * linearField x b t =
      (1/2 : ℂ) • ∑ c, ∑ i, (w i : ℂ) • (x i c * x i c) := by
  let L := linearField x b t
  have h : L * L + L * L = ∑ s : S × C, coefficient x b s * coefficient x b s := by
    unfold L linearField field
    rw [linear_anti t (coefficient x b) (coefficient x b) hcar
      (fun r s => coefficient_comm x b (t s) (fun i c => hxt i c s) r)
      (fun r s => coefficient_comm x b (t s) (fun i c => hxt i c s) r)]
    simp only [(position_coefficient_comm x b b hxx _ _).eq, sub_self, mul_zero,
      Finset.sum_const_zero, add_zero]
  change L * L = _
  calc
    L * L = (1/2 : ℂ) • (L * L + L * L) := by
      rw [smul_add, ← add_smul]
      norm_num
    _ = _ := by
      rw [h, contraction]
      simp only [hgram]
      congr 1
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · simp

/-- Exact kinetic/mass anticommutator, still with the unsymmetrized
spin contraction. Both scalar and fermionic differentiated terms appear. -/
theorem kinetic_mass (p x : I → C → R) (a b : I → S → ℝ) (t : S × C → R)
    (hcar : ∀ r s, t r * t s + t s * t r = if r = s then 1 else 0)
    (hpt : ∀ i c s, Commute (p i c) (t s))
    (hxt : ∀ i c s, Commute (x i c) (t s))
    (hpx : ∀ i c j d, p i c * x j d - x j d * p i c =
      if i = j ∧ c = d then (-Complex.I) • 1 else 0) :
    linearField p a t * linearField x b t + linearField x b t * linearField p a t =
      (∑ c, ∑ j, ∑ i, (dot (b j) (a i) : ℂ) • (x j c * p i c)) +
      ∑ r : S × C, ∑ s : S × C,
        t r * t s * (if r.2 = s.2 then
          (-Complex.I * ((∑ i, a i r.1 * b i s.1 : ℝ) : ℂ)) • 1 else 0) := by
  unfold linearField field
  rw [linear_anti t (coefficient p a) (coefficient x b) hcar
    (fun r s => coefficient_comm p a (t s) (fun i c => hpt i c s) r)
    (fun r s => coefficient_comm x b (t s) (fun i c => hxt i c s) r),
    contraction]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← commutator, kinetic_mass_comm p x a b hpx]

omit [DecidableEq I] in
/-- A multiplication potential contributes only the scalar contraction with
the mass when all its coefficients commute with mass and Majoranas. -/
theorem potential_mass (x : I → C → R) (b : I → S → ℝ) (t P : S × C → R)
    (hcar : ∀ r s, t r * t s + t s * t r = if r = s then 1 else 0)
    (hxt : ∀ i c s, Commute (x i c) (t s))
    (hPt : ∀ r s, Commute (P r) (t s))
    (hPx : ∀ r i c, Commute (P r) (x i c)) :
    field t P * linearField x b t + linearField x b t * field t P =
      ∑ s : S × C, coefficient x b s * P s := by
  unfold linearField field
  rw [linear_anti t P (coefficient x b) hcar (fun r s => hPt r s)
    (fun r s => coefficient_comm x b (t s) (fun i c => hxt i c s) r)]
  have hc (r s : S × C) : Commute (P r) (coefficient x b s) := by
    unfold coefficient
    exact Commute.sum_right _ _ _ fun i _ => (hPx r i s.2).smul_right _
  simp only [(hc _ _).eq, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

end
end FCP.BMNMassAlgebra

#print axioms FCP.BMNMassAlgebra.coefficient_comm
#print axioms FCP.BMNMassAlgebra.contraction
#print axioms FCP.BMNMassAlgebra.position_coefficient_comm
#print axioms FCP.BMNMassAlgebra.kinetic_mass_comm
#print axioms FCP.BMNMassAlgebra.mass_square
#print axioms FCP.BMNMassAlgebra.kinetic_mass
#print axioms FCP.BMNMassAlgebra.potential_mass
