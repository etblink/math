import LineCalc
import ColourNet

/-! LOCAL CANDIDATE, not qualified. Obligation S6: the scalar identities for the potential.

`T = ‖x‖²`, `V = Σ_{i<j} |x_i × x_j|²`, `M = xᵀx`:
`x·∇V = 4V`, `ΔV = 32 T`, `|∇V|² = 4 T V + 12 det M`, `0 ≤ det M`, `3 T det M ≤ V²`. All `x`, exact. -/
set_option autoImplicit false

namespace FCP.PotentialCalc
noncomputable section
open LineCalc Finset OAI.BFSSQuantum

local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-- Colour Gram matrix. -/
def M (a b : Fin 3) (x : B) : ℝ := ∑ i, x (i, a) * x (i, b)
theorem M_symm (a b : Fin 3) (x : B) : M a b x = M b a x := sum_congr rfl fun _ _ => mul_comm _ _

def T (x : B) : ℝ := M 0 0 x + M 1 1 x + M 2 2 x
/-- The potential as a polynomial. -/
def V (x : B) : ℝ := (M 0 0 x * M 1 1 x - M 0 1 x ^ 2) + (M 0 0 x * M 2 2 x - M 0 2 x ^ 2) + (M 1 1 x * M 2 2 x - M 1 2 x ^ 2)
def dt (x : B) : ℝ := M 0 0 x * (M 1 1 x * M 2 2 x - M 1 2 x ^ 2) - M 0 1 x * (M 0 1 x * M 2 2 x - M 1 2 x * M 0 2 x) + M 0 2 x * (M 0 1 x * M 1 2 x - M 1 1 x * M 0 2 x)

theorem T_eq (x : B) : T x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold T M
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]; ring

theorem V_eq (x : Boson 2) : ValleyForm.V x = V x := by
  rw [ColourNet.V_rows, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, ← T_eq x]
  have h : ∑ i : Fin 9, ‖ValleyForm.along (fun b => x (i, b)) x‖ ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, M a b x ^ 2 := by
    have h2 : ∀ a b : Fin 3, M a b x ^ 2 = ∑ i : Fin 9, ∑ j : Fin 9, (x (j, a) * x (j, b)) * (x (i, a) * x (i, b)) := fun a b => by
      unfold M; rw [sq, sum_mul_sum, sum_comm]
    rw [sum_congr rfl fun i _ => ColourNet.along_sq _ x, sum_congr rfl fun a _ => sum_congr rfl fun b _ => h2 a b]
    simp only [Fin.sum_univ_three, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change (∑ b : Fin 3, x (j, b) * x (i, b)) ^ 2 = _
    rw [Fin.sum_univ_three]; ring
  rw [h]
  simp only [Fin.sum_univ_three, M_symm 1 0, M_symm 2 0, M_symm 2 1]
  unfold T V; ring

/-! ### Derivatives. -/

def V₁ (p : Fin 9 × Fin 3) (x : B) : ℝ := 2 * T x * x p - 2 * (M p.2 0 x * x (p.1, 0) + M p.2 1 x * x (p.1, 1) + M p.2 2 x * x (p.1, 2))
def V₂ (p : Fin 9 × Fin 3) (x : B) : ℝ := 2 * T x + 2 * x p ^ 2 - 2 * (x (p.1, 0) ^ 2 + x (p.1, 1) ^ 2 + x (p.1, 2) ^ 2) - 2 * M p.2 p.2 x

theorem _root_.FCP.LineCalc.D1.mul {p : Fin 9 × Fin 3} {f f₁ g g₁ : B → ℝ} (hf : D1 p f f₁) (hg : D1 p g g₁) : D1 p (fun x => f x * g x) (fun x => f₁ x * g x + f x * g₁ x) := D1.bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem M_line (p : Fin 9 × Fin 3) (a b : Fin 3) : D1 p (M a b) (fun x => (if a = p.2 then x (p.1, b) else 0) + (if b = p.2 then x (p.1, a) else 0)) := fun x hx => by
  have h := HasDerivAt.sum (u := univ) fun i _ => (D1.mul (coord p (i, a)) (coord p (i, b))) x hx
  have e1 : (fun t : ℝ => M a b (x + t • e p)) = ∑ i, fun t : ℝ => (x + t • e p) (i, a) * (x + t • e p) (i, b) := by
    funext t; rw [Finset.sum_apply]; rfl
  rw [e1]
  convert h using 1
  rw [sum_add_distrib, sum_eq_single p.1 (fun i _ hi => by simp [Prod.ext_iff, hi]) (by simp), sum_eq_single p.1 (fun i _ hi => by simp [Prod.ext_iff, hi]) (by simp)]
  simp [Prod.ext_iff]

theorem _root_.FCP.LineCalc.D1.sub {p : Fin 9 × Fin 3} {f f₁ g g₁ : B → ℝ} (hf : D1 p f f₁) (hg : D1 p g g₁) : D1 p (fun x => f x - g x) (fun x => f₁ x - g₁ x) := fun x hx => (hf x hx).sub (hg x hx)

theorem T_line (p : Fin 9 × Fin 3) : D1 p T (fun x => 2 * x p) := by
  refine (((M_line p 0 0).add (M_line p 1 1)).add (M_line p 2 2)).congr fun x _ => ?_
  obtain ⟨k, c⟩ := p
  fin_cases c <;> simp <;> ring

theorem V_D2 : D2 V V₁ V₂ := fun p => by
  constructor
  · have m := fun a b => M_line p a b
    have h := ((((m 0 0).mul (m 1 1)).sub ((m 0 1).mul (m 0 1))).add (((m 0 0).mul (m 2 2)).sub ((m 0 2).mul (m 0 2)))).add (((m 1 1).mul (m 2 2)).sub ((m 1 2).mul (m 1 2)))
    have e1 : V = fun x => (M 0 0 x * M 1 1 x - M 0 1 x * M 0 1 x) + (M 0 0 x * M 2 2 x - M 0 2 x * M 0 2 x) + (M 1 1 x * M 2 2 x - M 1 2 x * M 1 2 x) := by funext x; unfold V; ring
    rw [e1]
    refine h.congr fun x _ => ?_
    obtain ⟨k, c⟩ := p
    unfold V₁ T
    fin_cases c <;> simp [M_symm 1 0, M_symm 2 0, M_symm 2 1] <;> ring
  · have cc := fun b => coord p (p.1, b)
    have h1 := ((D1.const (p := p) (2 : ℝ)).mul (T_line p)).mul (coord p p)
    have h2 := (D1.const (p := p) (2 : ℝ)).mul ((((M_line p p.2 0).mul (cc 0)).add ((M_line p p.2 1).mul (cc 1))).add ((M_line p p.2 2).mul (cc 2)))
    refine (h1.sub h2).congr fun x _ => ?_
    obtain ⟨k, c⟩ := p
    unfold V₂
    fin_cases c <;> simp <;> ring

/-! ### Identities. -/

theorem rows (x : B) (a b c : ℝ) : ∑ k : Fin 9, (a * x (k, 0) + b * x (k, 1) + c * x (k, 2)) ^ 2 = a ^ 2 * M 0 0 x + b ^ 2 * M 1 1 x + c ^ 2 * M 2 2 x + 2 * a * b * M 0 1 x + 2 * a * c * M 0 2 x + 2 * b * c * M 1 2 x := by
  unfold M
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem euler (x : B) : ∑ p, x p * V₁ p x = 4 * V x := by
  have h : ∀ k : Fin 9, ∑ c, x (k, c) * V₁ (k, c) x = 2 * T x * (x (k, 0) * x (k, 0) + x (k, 1) * x (k, 1) + x (k, 2) * x (k, 2)) - 2 * (M 0 0 x * (x (k, 0) * x (k, 0)) + M 1 1 x * (x (k, 1) * x (k, 1)) + M 2 2 x * (x (k, 2) * x (k, 2)) + 2 * M 0 1 x * (x (k, 0) * x (k, 1)) + 2 * M 0 2 x * (x (k, 0) * x (k, 2)) + 2 * M 1 2 x * (x (k, 1) * x (k, 2))) := fun k => by
    rw [Fin.sum_univ_three]; unfold V₁; simp only [M_symm 1 0, M_symm 2 0, M_symm 2 1]; ring
  rw [Fintype.sum_prod_type]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_add_distrib]
  have e : ∀ a b, ∑ k : Fin 9, x (k, a) * x (k, b) = M a b x := fun _ _ => rfl
  simp only [e]
  unfold T V; ring

theorem laplace (x : B) : ∑ p, V₂ p x = 32 * T x := by
  have h : ∀ k : Fin 9, ∑ c, V₂ (k, c) x = 6 * T x - 4 * (x (k, 0) * x (k, 0) + x (k, 1) * x (k, 1) + x (k, 2) * x (k, 2)) - 2 * T x := fun k => by
    rw [Fin.sum_univ_three]; unfold V₂; unfold T; ring
  rw [Fintype.sum_prod_type]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_add_distrib]
  have e : ∀ a b, ∑ k : Fin 9, x (k, a) * x (k, b) = M a b x := fun _ _ => rfl
  simp only [e, sum_const, card_univ, Fintype.card_fin]
  unfold T; ring

theorem gradient (x : B) : ∑ p, V₁ p x ^ 2 = 4 * T x * V x + 12 * dt x := by
  rw [Fintype.sum_prod_type, sum_comm, Fin.sum_univ_three]
  have h0 : ∀ k : Fin 9, V₁ (k, 0) x = 2 * (T x - M 0 0 x) * x (k, 0) + (-2 * M 0 1 x) * x (k, 1) + (-2 * M 0 2 x) * x (k, 2) := fun k => by unfold V₁; ring
  have h1 : ∀ k : Fin 9, V₁ (k, 1) x = (-2 * M 0 1 x) * x (k, 0) + 2 * (T x - M 1 1 x) * x (k, 1) + (-2 * M 1 2 x) * x (k, 2) := fun k => by unfold V₁; simp only [M_symm 1 0]; ring
  have h2 : ∀ k : Fin 9, V₁ (k, 2) x = (-2 * M 0 2 x) * x (k, 0) + (-2 * M 1 2 x) * x (k, 1) + 2 * (T x - M 2 2 x) * x (k, 2) := fun k => by unfold V₁; simp only [M_symm 2 0, M_symm 2 1]; ring
  simp only [h0, h1, h2, rows]
  unfold T V dt; ring

theorem dt_nonneg (x : B) : 0 ≤ dt x := by
  let X : Matrix (Fin 9) (Fin 3) ℝ := Matrix.of fun i a => x (i, a)
  have h := (Matrix.posSemidef_conjTranspose_mul_self X).det_nonneg
  have e : ∀ a b, (X.conjTranspose * X) a b = M a b x := fun a b => by simp [X, Matrix.mul_apply, M]
  rw [Matrix.det_fin_three] at h
  simp only [e, M_symm 1 0, M_symm 2 0, M_symm 2 1] at h
  unfold dt; linarith

theorem dt_le (x : B) : 3 * T x * dt x ≤ V x ^ 2 := by
  have h : V x ^ 2 - 3 * T x * dt x = 1 / 2 * (((M 1 1 x * M 2 2 x - M 1 2 x ^ 2) - (M 0 0 x * M 2 2 x - M 0 2 x ^ 2)) ^ 2 + ((M 1 1 x * M 2 2 x - M 1 2 x ^ 2) - (M 0 0 x * M 1 1 x - M 0 1 x ^ 2)) ^ 2 + ((M 0 0 x * M 2 2 x - M 0 2 x ^ 2) - (M 0 0 x * M 1 1 x - M 0 1 x ^ 2)) ^ 2)
      + 3 * ((M 0 2 x * M 1 2 x - M 0 1 x * M 2 2 x) ^ 2 + (M 0 1 x * M 1 2 x - M 0 2 x * M 1 1 x) ^ 2 + (M 0 1 x * M 0 2 x - M 0 0 x * M 1 2 x) ^ 2) := by
    unfold T V dt; ring
  nlinarith [sq_nonneg ((M 1 1 x * M 2 2 x - M 1 2 x ^ 2) - (M 0 0 x * M 2 2 x - M 0 2 x ^ 2)), sq_nonneg ((M 1 1 x * M 2 2 x - M 1 2 x ^ 2) - (M 0 0 x * M 1 1 x - M 0 1 x ^ 2)), sq_nonneg ((M 0 0 x * M 2 2 x - M 0 2 x ^ 2) - (M 0 0 x * M 1 1 x - M 0 1 x ^ 2)), sq_nonneg (M 0 2 x * M 1 2 x - M 0 1 x * M 2 2 x), sq_nonneg (M 0 1 x * M 1 2 x - M 0 2 x * M 1 1 x), sq_nonneg (M 0 1 x * M 0 2 x - M 0 0 x * M 1 2 x)]

#print axioms V_eq
#print axioms V_D2
#print axioms euler
#print axioms laplace
#print axioms gradient
#print axioms dt_nonneg
#print axioms dt_le
end
end FCP.PotentialCalc
