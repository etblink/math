import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic
namespace FCP.BMNFinite
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℝ A]

def factor (K : A) (t : ℝ) : A :=
  Real.cos (t/4) • (1 : A) + Real.sin (t/4) • K

omit [Algebra ℝ A] in
theorem pair_sq (a b : A) (ha : a*a=1) (hb : b*b=1)
    (hab : b*a=-(a*b)) : (a*b)*(a*b) = -1 := by
  calc
    (a*b)*(a*b) = a*(b*a)*b := by noncomm_ring
    _ = -((a*a)*(b*b)) := by rw [hab]; noncomm_ring
    _ = -1 := by simp [ha,hb]

theorem factor_zero (K : A) : factor K 0 = 1 := by simp [factor]

theorem factor_add (K : A) (hK : K*K = -1) (s t : ℝ) :
    factor K (s+t) = factor K s * factor K t := by
  unfold factor
  rw [add_div, Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hK, smul_neg]
  module

theorem factor_inverse (K : A) (hK : K*K = -1) (t : ℝ) :
    factor K t * factor K (-t) = 1 := by
  rw [← factor_add K hK, add_neg_cancel, factor_zero]

theorem factor_commute (K L : A) (h : Commute K L) (s t : ℝ) :
    Commute (factor K s) (factor L t) := by
  show factor K s * factor L t = factor L t * factor K s
  unfold factor
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h.eq]
  module

theorem factor_full (K : A) : factor K (2*Real.pi) = K := by
  have h : 2*Real.pi/4 = Real.pi/2 := by ring
  simp [factor,h,Real.cos_pi_div_two,Real.sin_pi_div_two]

theorem factor_double_full (K : A) : factor K (4*Real.pi) = -1 := by
  simp [factor, show 4*Real.pi/4 = Real.pi by ring]

theorem factor_conjugate (K a : A) (hK : K*K = -1)
    (h : K*a = -(a*K)) (t : ℝ) :
    factor K t * a * factor K (-t) =
      Real.cos (t/2) • a + Real.sin (t/2) • (K*a) := by
  have hKaK : K*a*K = a := by
    calc
      K*a*K = -(a*K)*K := by rw [h]
      _ = -(a*(K*K)) := by noncomm_ring
      _ = a := by simp [hK]
  have hh : t/2 = t/4 + t/4 := by ring
  unfold factor
  rw [hh, Real.cos_add, Real.sin_add]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hKaK]
  rw [h]
  module

theorem factor_commuting_conjugate (K a : A) (hK : K*K = -1)
    (h : Commute K a) (t : ℝ) :
    factor K t * a * factor K (-t) = a := by
  have h' : Commute (factor K t) a := by
    show factor K t * a = a * factor K t
    simp only [factor, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, h.eq]
  rw [h'.eq, mul_assoc, factor_inverse K hK, mul_one]

def action (L : List A) (t : ℝ) : A :=
  (L.map (fun K => factor K t)).prod

@[simp] theorem action_nil (t : ℝ) : action ([] : List A) t = 1 := rfl
@[simp] theorem action_cons (K : A) (L : List A) (t : ℝ) :
    action (K :: L) t = factor K t * action L t := rfl

theorem action_commute (K : A) (L : List A)
    (h : ∀ J ∈ L, Commute K J) (s t : ℝ) :
    Commute (factor K s) (action L t) := by
  induction L with
  | nil => simp
  | cons J L ih =>
    rw [action_cons]
    exact (factor_commute K J (h J (by simp)) s t).mul_right
      (ih (fun H hH => h H (by simp [hH])))

theorem action_zero (L : List A) : action L 0 = 1 := by
  induction L with
  | nil => rfl
  | cons J L ih => simp [factor_zero, ih]

theorem action_add (L : List A) (hc : L.Pairwise Commute)
    (hs : ∀ K ∈ L, K*K = -1) (s t : ℝ) :
    action L (s+t) = action L s * action L t := by
  induction L with
  | nil => simp
  | cons K L ih =>
    rw [List.pairwise_cons] at hc
    simp only [action_cons]
    rw [factor_add K (hs K (by simp)), ih hc.2 (fun J hJ => hs J (by simp [hJ]))]
    have ht := action_commute K L hc.1 t s
    calc
      (factor K s * factor K t) * (action L s * action L t) =
        factor K s * (factor K t * action L s) * action L t := by noncomm_ring
      _ = _ := by rw [ht.eq]; noncomm_ring

theorem action_inverse (L : List A) (hc : L.Pairwise Commute)
    (hs : ∀ K ∈ L, K*K = -1) (t : ℝ) :
    action L t * action L (-t) = 1 := by
  rw [← action_add L hc hs, add_neg_cancel, action_zero]

theorem action_full (L : List A) : action L (2*Real.pi) = L.prod := by
  induction L with
  | nil => rfl
  | cons K L ih => simp [factor_full, ih]

theorem action_double_full (L : List A) :
    action L (4*Real.pi) = (-1 : A)^L.length := by
  induction L with
  | nil => simp
  | cons K L ih => simp [factor_double_full, ih, pow_succ']

#print axioms pair_sq
#print axioms factor_add
#print axioms factor_conjugate
#print axioms factor_commuting_conjugate
#print axioms action_add
#print axioms action_inverse
#print axioms action_full
#print axioms action_double_full
end
end FCP.BMNFinite
