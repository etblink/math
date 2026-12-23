import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-! LOCAL CANDIDATE, not qualified. The classical rotational energy bound for three colours of spatial vectors.

`x a`, `p a` (`a : Fin 3`) are the position and momentum of colour `a`, vectors in `EuclideanSpace ℝ ι`.
`energy = ½ Σ ‖p a‖² + Σ_{a<b} |x a ∧ x b|²`; `ang x p` is the bilinear form of `L = x pᵀ - p xᵀ`.

`rotational_bound`: for every unit colour vector `n`, `u = Σ n a • x a`, every orthonormal family `(e k, f k)`
and every `Λ` bounding `ang x p` on orthonormal pairs,
  `√2 ‖u‖ (Σ k, ang x p (e k) (f k) - Λ) ≤ energy x p`.
In a normal form of `L` with plane momenta `lam`, the bracket is their sum minus the largest
(`rotational_bound_normalForm`). At most three plane momenta are nonzero (`normalForm_card_le_three`).
The constant `√2` cannot be increased (`rotational_bound_sharp`).
Classical statement only; no quantum or spectral claim. -/
set_option autoImplicit false

namespace FCP.RotationalEnergyBound
noncomputable section
open scoped RealInnerProductSpace

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `v ᵀ L w` for `L = Σ a, x a (p a)ᵀ - p a (x a)ᵀ`. -/
def ang (x p : Fin 3 → E) (v w : E) : ℝ :=
  ∑ a, (⟪x a, v⟫ * ⟪p a, w⟫ - ⟪p a, v⟫ * ⟪x a, w⟫)

theorem wedge_cauchy (u x w : E) (h : ⟪u, w⟫ = 0) :
    (‖u‖ * ⟪x, w⟫) ^ 2 ≤ (‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2) * ‖w‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  set z : E := (‖u‖ ^ 2) • x - ⟪u, x⟫ • u with hz
  have h1 : ⟪z, w⟫ = ‖u‖ ^ 2 * ⟪x, w⟫ := by
    rw [hz, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h, mul_zero, sub_zero]
  have h2 : ‖z‖ ^ 2 = ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2) := by
    rw [hz, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u x, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h3 : ⟪z, w⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z w) 2
  rw [h1, h2] at h3
  have h4 : ‖u‖ ^ 2 * (‖u‖ * ⟪x, w⟫) ^ 2 ≤
      ‖u‖ ^ 2 * ((‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2) * ‖w‖ ^ 2) := by
    calc _ = (‖u‖ ^ 2 * ⟪x, w⟫) ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 hu2

/-- A skew `J` with `J³ = -J` is a contraction. -/
theorem skew_contraction (J : E →ₗ[ℝ] E) (hs : ∀ v w, ⟪v, J w⟫ = -⟪J v, w⟫)
    (h3 : ∀ v, J (J (J v)) = -J v) (v : E) : ‖J v‖ ≤ ‖v‖ := by
  have h1 : ‖J v‖ ^ 2 = -⟪v, J (J v)⟫ := by
    rw [← real_inner_self_eq_norm_sq, hs v (J v), neg_neg]
  have h2 : ‖J (J v)‖ ^ 2 = ‖J v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hs (J (J v)) (J v), h3, inner_neg_left, neg_neg]
  have h4 : ‖J v‖ ^ 2 ≤ ‖v‖ * ‖J v‖ := by
    have := abs_real_inner_le_norm v (J (J v))
    have h5 : ‖J (J v)‖ = ‖J v‖ := by
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
    rw [h5] at this
    rw [h1]
    exact (neg_le_abs _).trans this
  by_cases h0 : ‖J v‖ = 0
  · rw [h0]; exact norm_nonneg v
  · have : 0 < ‖J v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Removing from `J` the plane it spans with a given `u` leaves a skew contraction that kills `u`. -/
theorem exists_killing (J : E →ₗ[ℝ] E) (hs : ∀ v w, ⟪v, J w⟫ = -⟪J v, w⟫)
    (h3 : ∀ v, J (J (J v)) = -J v) (u : E) :
    (∀ v, ⟪u, J v⟫ = 0) ∨
    ∃ a b : E, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧
      (∀ v, ⟪u, J v - (⟪b, v⟫ • a - ⟪a, v⟫ • b)⟫ = 0) ∧
      (∀ v, ‖J v - (⟪b, v⟫ • a - ⟪a, v⟫ • b)‖ ≤ ‖v‖) := by
  by_cases h0 : J u = 0
  · left; intro v; rw [hs, h0, inner_zero_left, neg_zero]
  right
  have hρ : ‖J u‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hself : ∀ v, ⟪v, J v⟫ = 0 := fun v => by
    have := hs v v; rw [real_inner_comm] at this; linarith [real_inner_comm v (J v)]
  have hJJ : ‖J (J u)‖ = ‖J u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hs (J (J u)) (J u), h3, inner_neg_left, neg_neg]
  set c : ℝ := ‖J u‖⁻¹ with hc
  have hc1 : c * ‖J u‖ = 1 := inv_mul_cancel₀ hρ
  have hcpos : 0 < c := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hρ))
  set a : E := -(c • J (J u)) with ha
  set b : E := -(c • J u) with hb
  have hJa : J a = -b := by rw [ha, hb, map_neg, map_smul, h3, smul_neg]
  have hJb : J b = a := by rw [ha, hb, map_neg, map_smul]
  have hna : ‖a‖ = 1 := by rw [ha, norm_neg, norm_smul, Real.norm_of_nonneg hcpos.le, hJJ, hc1]
  have hnb : ‖b‖ = 1 := by rw [hb, norm_neg, norm_smul, Real.norm_of_nonneg hcpos.le, hc1]
  have hab : ⟪a, b⟫ = 0 := by rw [← hJb, real_inner_comm]; exact hself b
  have hau : ⟪a, u⟫ = ‖J u‖ := by
    have h1 : ⟪J (J u), u⟫ = -‖J u‖ ^ 2 := by
      have := hs (J u) u
      rw [real_inner_self_eq_norm_sq] at this
      linarith
    rw [ha, inner_neg_left, real_inner_smul_left, h1]
    calc -(c * -‖J u‖ ^ 2) = (c * ‖J u‖) * ‖J u‖ := by ring
      _ = _ := by rw [hc1, one_mul]
  have hbu : ⟪b, u⟫ = 0 := by
    rw [hb, inner_neg_left, real_inner_smul_left, real_inner_comm, hself, mul_zero, neg_zero]
  refine ⟨a, b, hna, hnb, hab, fun v => ?_, fun v => ?_⟩
  · have hJu : J u = -(‖J u‖ • b) := by
      rw [hb, smul_neg, neg_neg, smul_smul, mul_comm, hc1, one_smul]
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm a u, real_inner_comm b u, hau, hbu, hs u v]
    have : ⟪J u, v⟫ = -(‖J u‖ * ⟪b, v⟫) := by
      conv_lhs => rw [hJu]
      rw [inner_neg_left, real_inner_smul_left]
    rw [this]; ring
  · set q : E := v - ⟪a, v⟫ • a - ⟪b, v⟫ • b with hq
    have hKq : J v - (⟪b, v⟫ • a - ⟪a, v⟫ • b) = J q := by
      rw [hq, map_sub, map_sub, map_smul, map_smul, hJa, hJb]
      module
    have hqv : ‖q‖ ^ 2 = ‖v‖ ^ 2 - ⟪a, v⟫ ^ 2 - ⟪b, v⟫ ^ 2 := by
      have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hna, one_pow]
      have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnb, one_pow]
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, haa, hbb, hab,
        real_inner_comm a v, real_inner_comm b v, real_inner_comm a b]
      ring
    rw [hKq]
    refine (skew_contraction J hs h3 q).trans ?_
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hqv]; nlinarith [sq_nonneg ⟪a, v⟫, sq_nonneg ⟪b, v⟫]

/-- The partial complex structure of an orthonormal family of planes. -/
def planeJ {m : ℕ} (e f : Fin m → E) : E →ₗ[ℝ] E :=
  ∑ k, (((innerₛₗ ℝ (f k)).smulRight (e k)) - ((innerₛₗ ℝ (e k)).smulRight (f k)))

theorem planeJ_apply {m : ℕ} (e f : Fin m → E) (v : E) :
    planeJ e f v = ∑ k, (⟪f k, v⟫ • e k - ⟪e k, v⟫ • f k) := by
  simp [planeJ, LinearMap.sum_apply]

/-- Orthonormality of the family `(e, f)`, spelled out. -/
structure Planes {m : ℕ} (e f : Fin m → E) : Prop where
  ee : ∀ j k, ⟪e j, e k⟫ = if j = k then 1 else 0
  ff : ∀ j k, ⟪f j, f k⟫ = if j = k then 1 else 0
  ef : ∀ j k, ⟪e j, f k⟫ = 0

variable {m : ℕ} {e f : Fin m → E}

theorem planeJ_e (h : Planes e f) (k : Fin m) : planeJ e f (e k) = -f k := by
  rw [planeJ_apply]
  have : ∀ j, ⟪f j, e k⟫ • e j - ⟪e j, e k⟫ • f j = if j = k then -f j else 0 := fun j => by
    rw [real_inner_comm, h.ef, h.ee]; split_ifs <;> simp
  simp [this]

theorem planeJ_f (h : Planes e f) (k : Fin m) : planeJ e f (f k) = e k := by
  rw [planeJ_apply]
  have : ∀ j, ⟪f j, f k⟫ • e j - ⟪e j, f k⟫ • f j = if j = k then e j else 0 := fun j => by
    rw [h.ef, h.ff]; split_ifs <;> simp
  simp [this]

theorem planeJ_skew (e f : Fin m → E) (v w : E) : ⟪v, planeJ e f w⟫ = -⟪planeJ e f v, w⟫ := by
  rw [planeJ_apply, planeJ_apply, inner_sum, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm v (e k), real_inner_comm v (f k)]
  ring

theorem planeJ_cube (h : Planes e f) (v : E) :
    planeJ e f (planeJ e f (planeJ e f v)) = -planeJ e f v := by
  conv_lhs => rw [planeJ_apply e f v]
  rw [map_sum, map_sum, planeJ_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sub, map_smul, planeJ_e h, planeJ_f h, map_neg]
  module

theorem sum_inner_planeJ (e f : Fin m → E) (x p : Fin 3 → E) :
    ∑ a, ⟪x a, planeJ e f (p a)⟫ = ∑ k, ang x p (e k) (f k) := by
  simp only [planeJ_apply, inner_sum, ang]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (p a) (e k),
    real_inner_comm (p a) (f k)]
  ring

/-- Core estimate: the planes, less the best one, are carried by the parts of `x a` transverse to `u`. -/
theorem planes_le (h : Planes e f) (x p : Fin 3 → E) (u : E) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫ = 0 → ang x p v w ≤ Λ) :
    Real.sqrt 2 * ‖u‖ * (∑ k, ang x p (e k) (f k) - Λ) ≤
      1 / 2 * ∑ a, ‖p a‖ ^ 2 + ∑ a, (‖u‖ ^ 2 * ‖x a‖ ^ 2 - ⟪u, x a⟫ ^ 2) := by
  have key : ∃ K : E → E, (∀ v, ⟪u, K v⟫ = 0) ∧ (∀ v, ‖K v‖ ≤ ‖v‖) ∧
      ∑ k, ang x p (e k) (f k) - Λ ≤ ∑ a, ⟪x a, K (p a)⟫ := by
    rcases exists_killing (planeJ e f) (planeJ_skew e f) (planeJ_cube h) u with h0 | ⟨a, b, ha, hb, hab, h1, h2⟩
    · refine ⟨planeJ e f, h0, skew_contraction _ (planeJ_skew e f) (planeJ_cube h), ?_⟩
      rw [sum_inner_planeJ]; linarith
    · refine ⟨fun v => planeJ e f v - (⟪b, v⟫ • a - ⟪a, v⟫ • b), h1, h2, ?_⟩
      have : ∑ c, ⟪x c, planeJ e f (p c) - (⟪b, p c⟫ • a - ⟪a, p c⟫ • b)⟫ =
          ∑ k, ang x p (e k) (f k) - ang x p a b := by
        rw [← sum_inner_planeJ, ang, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm (p c) a, real_inner_comm (p c) b]
        ring
      rw [this]
      linarith [hΛ a b ha hb hab]
  obtain ⟨K, hK0, hK1, hK2⟩ := key
  have hs : 0 ≤ Real.sqrt 2 * ‖u‖ := by positivity
  refine (mul_le_mul_of_nonneg_left hK2 hs).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hw := wedge_cauchy u (x a) (K (p a)) (hK0 _)
  have hg : 0 ≤ ‖u‖ ^ 2 * ‖x a‖ ^ 2 - ⟪u, x a⟫ ^ 2 := by
    have := abs_real_inner_le_norm u (x a)
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs, mul_pow] at this
    linarith
  set g := ‖u‖ ^ 2 * ‖x a‖ ^ 2 - ⟪u, x a⟫ ^ 2 with hgdef
  have hq : (‖u‖ * ⟪x a, K (p a)⟫) ^ 2 ≤ g * ‖p a‖ ^ 2 :=
    hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hK1 _) 2) hg)
  have h2 : (Real.sqrt 2 * ‖u‖ * ⟪x a, K (p a)⟫) ^ 2 ≤ (1 / 2 * ‖p a‖ ^ 2 + g) ^ 2 := by
    calc _ = Real.sqrt 2 ^ 2 * (‖u‖ * ⟪x a, K (p a)⟫) ^ 2 := by ring
      _ = 2 * (‖u‖ * ⟪x a, K (p a)⟫) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ ≤ 2 * (g * ‖p a‖ ^ 2) := by linarith
      _ ≤ _ := by nlinarith [sq_nonneg (1 / 2 * ‖p a‖ ^ 2 - g)]
  exact le_of_sq_le_sq h2 (by positivity)

end Abstract

section Coordinates
variable {ι : Type*} [Fintype ι]

/-- `Σ_{a<b} |x a ∧ x b|²`, each wedge square written as half the sum over ordered spatial pairs. -/
def potential (x : Fin 3 → EuclideanSpace ℝ ι) : ℝ :=
  1 / 2 * ∑ i, ∑ j, ((x 0 i * x 1 j - x 1 i * x 0 j) ^ 2 + (x 0 i * x 2 j - x 2 i * x 0 j) ^ 2 +
    (x 1 i * x 2 j - x 2 i * x 1 j) ^ 2)

def energy (x p : Fin 3 → EuclideanSpace ℝ ι) : ℝ :=
  1 / 2 * ∑ a, ‖p a‖ ^ 2 + potential x

theorem lagrange (u v : EuclideanSpace ℝ ι) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = 1 / 2 * ∑ i, ∑ j, (u i * v j - v i * u j) ^ 2 := by
  have h : ∀ i j, (u i * v j - v i * u j) ^ 2 =
      u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2 - 2 * ((u i * v i) * (u j * v j)) := fun i j => by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have : ⟪u, v⟫ = ∑ i, u i * v i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [this]; ring

/-- The potential dominates its part along any unit colour direction (`|n × w|² ≤ |w|²` pointwise). -/
theorem potential_ge (x : Fin 3 → EuclideanSpace ℝ ι) (n : Fin 3 → ℝ) (hn : ∑ a, n a ^ 2 = 1) :
    ∑ a, (‖∑ b, n b • x b‖ ^ 2 * ‖x a‖ ^ 2 - ⟪∑ b, n b • x b, x a⟫ ^ 2) ≤ potential x := by
  simp only [lagrange, potential, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hn ⊢
  set A := x 0 i * x 1 j - x 1 i * x 0 j
  set B := x 0 i * x 2 j - x 2 i * x 0 j
  set C := x 1 i * x 2 j - x 2 i * x 1 j
  have e0 : (n 0 * x 0 i + n 1 * x 1 i + n 2 * x 2 i) * x 0 j - x 0 i * (n 0 * x 0 j + n 1 * x 1 j + n 2 * x 2 j)
      = -(n 1 * A + n 2 * B) := by simp only [A, B]; ring
  have e1 : (n 0 * x 0 i + n 1 * x 1 i + n 2 * x 2 i) * x 1 j - x 1 i * (n 0 * x 0 j + n 1 * x 1 j + n 2 * x 2 j)
      = n 0 * A - n 2 * C := by simp only [A, C]; ring
  have e2 : (n 0 * x 0 i + n 1 * x 1 i + n 2 * x 2 i) * x 2 j - x 2 i * (n 0 * x 0 j + n 1 * x 1 j + n 2 * x 2 j)
      = n 0 * B + n 1 * C := by simp only [B, C]; ring
  rw [e0, e1, e2]
  have : A ^ 2 + B ^ 2 + C ^ 2 - ((-(n 1 * A + n 2 * B)) ^ 2 + (n 0 * A - n 2 * C) ^ 2 + (n 0 * B + n 1 * C) ^ 2) =
      (n 0 * C - n 1 * B + n 2 * A) ^ 2 + (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) * (A ^ 2 + B ^ 2 + C ^ 2) := by ring
  rw [hn, sub_self, zero_mul, add_zero] at this
  linarith [sq_nonneg (n 0 * C - n 1 * B + n 2 * A)]

/-- **Rotational energy bound.** -/
theorem rotational_bound {m : ℕ} (x p : Fin 3 → EuclideanSpace ℝ ι) (n : Fin 3 → ℝ) (hn : ∑ a, n a ^ 2 = 1)
    (e f : Fin m → EuclideanSpace ℝ ι) (h : Planes e f) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫ = 0 → ang x p v w ≤ Λ) :
    Real.sqrt 2 * ‖∑ b, n b • x b‖ * (∑ k, ang x p (e k) (f k) - Λ) ≤ energy x p :=
  (planes_le h x p _ Λ hΛ0 hΛ).trans (add_le_add_right (potential_ge x n hn) _)

end Coordinates

section NormalForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- `L = Σ lam k (e k ∧ f k)` with orthonormal planes: `lam` are the plane angular momenta. -/
structure NormalForm (x p : Fin 3 → E) (e f : Fin m → E) (lam : Fin m → ℝ) : Prop where
  planes : Planes e f
  nonneg : ∀ k, 0 ≤ lam k
  form : ∀ v w, ang x p v w = ∑ k, lam k * (⟪e k, v⟫ * ⟪f k, w⟫ - ⟪f k, v⟫ * ⟪e k, w⟫)

variable {x p : Fin 3 → E} {e f : Fin m → E} {lam : Fin m → ℝ}

theorem NormalForm.ang_plane (h : NormalForm x p e f lam) (k : Fin m) : ang x p (e k) (f k) = lam k := by
  rw [h.form]
  have : ∀ j, lam j * (⟪e j, e k⟫ * ⟪f j, f k⟫ - ⟪f j, e k⟫ * ⟪e j, f k⟫) = if j = k then lam j else 0 := fun j => by
    rw [h.planes.ee, h.planes.ff, h.planes.ef]; split_ifs <;> simp
  simp [this]

theorem planes_orthonormal (h : Planes e f) : Orthonormal ℝ (Sum.elim e f) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (j | j) (k | k)
  · simpa using h.ee j k
  · simpa using h.ef j k
  · simpa [real_inner_comm] using h.ef k j
  · simpa using h.ff j k

/-- On orthonormal pairs the form is at most the largest plane momentum. -/
theorem NormalForm.ang_le (h : NormalForm x p e f lam) (Λ : ℝ) (hΛ : ∀ k, lam k ≤ Λ) (hΛ0 : 0 ≤ Λ) (v w : E)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ang x p v w ≤ Λ := by
  have bessel : ∀ z : E, ‖z‖ = 1 → ∑ k, (⟪e k, z⟫ ^ 2 + ⟪f k, z⟫ ^ 2) ≤ 1 := fun z hz => by
    have := (planes_orthonormal h.planes).sum_inner_products_le (x := z) (s := Finset.univ)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs, hz, one_pow] at this
    rwa [Finset.sum_add_distrib]
  rw [h.form]
  calc _ ≤ ∑ k, Λ * (1 / 2 * ((⟪e k, v⟫ ^ 2 + ⟪f k, v⟫ ^ 2) + (⟪e k, w⟫ ^ 2 + ⟪f k, w⟫ ^ 2))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : ⟪e k, v⟫ * ⟪f k, w⟫ - ⟪f k, v⟫ * ⟪e k, w⟫ ≤
            1 / 2 * ((⟪e k, v⟫ ^ 2 + ⟪f k, v⟫ ^ 2) + (⟪e k, w⟫ ^ 2 + ⟪f k, w⟫ ^ 2)) := by
          nlinarith [sq_nonneg (⟪e k, v⟫ - ⟪f k, w⟫), sq_nonneg (⟪f k, v⟫ + ⟪e k, w⟫)]
        exact (mul_le_mul_of_nonneg_left h1 (h.nonneg k)).trans
          (mul_le_mul_of_nonneg_right (hΛ k) (by positivity))
    _ = Λ * (1 / 2 * (∑ k, (⟪e k, v⟫ ^ 2 + ⟪f k, v⟫ ^ 2) + ∑ k, (⟪e k, w⟫ ^ 2 + ⟪f k, w⟫ ^ 2))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ Λ * (1 / 2 * (1 + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith [bessel v hv, bessel w hw]) hΛ0
    _ = Λ := by ring

/-- `L` has rank at most six, so at most three plane momenta are nonzero. -/
theorem normalForm_card_le_three (h : NormalForm x p e f lam) (hpos : ∀ k, 0 < lam k) : m ≤ 3 := by
  classical
  set S : Submodule ℝ E := Submodule.span ℝ (Set.range (Sum.elim x p)) with hS
  have hx : ∀ a, x a ∈ S := fun a => Submodule.subset_span ⟨Sum.inl a, rfl⟩
  have hp : ∀ a, p a ∈ S := fun a => Submodule.subset_span ⟨Sum.inr a, rfl⟩
  have hcol : ∀ w, ∑ a, (⟪p a, w⟫ • x a - ⟪x a, w⟫ • p a) =
      ∑ k, lam k • (⟪f k, w⟫ • e k - ⟪e k, w⟫ • f k) := fun w => by
    refine ext_inner_right ℝ fun v => ?_
    have := h.form v w
    simp only [ang] at this
    simp only [sum_inner, inner_sub_left, real_inner_smul_left]
    calc _ = ∑ a, (⟪x a, v⟫ * ⟪p a, w⟫ - ⟪p a, v⟫ * ⟪x a, w⟫) := Finset.sum_congr rfl fun a _ => by ring
      _ = _ := this
      _ = _ := Finset.sum_congr rfl fun k _ => by ring
  have hmem : ∀ w, ∑ k, lam k • (⟪f k, w⟫ • e k - ⟪e k, w⟫ • f k) ∈ S := fun w => by
    rw [← hcol]
    exact S.sum_mem fun a _ => S.sub_mem (S.smul_mem _ (hx a)) (S.smul_mem _ (hp a))
  have he : ∀ k, e k ∈ S := fun k => by
    have := hmem (f k)
    have h1 : ∀ j, lam j • (⟪f j, f k⟫ • e j - ⟪e j, f k⟫ • f j) = if j = k then lam j • e j else 0 := fun j => by
      rw [h.planes.ff, h.planes.ef]; split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact (S.smul_mem_iff (hpos k).ne').mp this
  have hf : ∀ k, f k ∈ S := fun k => by
    have := hmem (e k)
    have h1 : ∀ j, lam j • (⟪f j, e k⟫ • e j - ⟪e j, e k⟫ • f j) = if j = k then -(lam j • f j) else 0 := fun j => by
      rw [h.planes.ee, real_inner_comm, h.planes.ef]; split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact (S.smul_mem_iff (hpos k).ne').mp (S.neg_mem_iff.mp this)
  have hli := (planes_orthonormal h.planes).linearIndependent
  have hle : Submodule.span ℝ (Set.range (Sum.elim e f)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k | k, rfl⟩
    · exact he k
    · exact hf k
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at h1
  have h2 := finrank_range_le_card (R := ℝ) (Sum.elim x p)
  rw [Set.finrank, ← hS] at h2
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
  omega

end NormalForm

section Main
variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- **Normal-form statement.** `√2 r (Σ lam - max lam) ≤ E`, with `r = |x n|` for any unit colour vector `n`;
taking the top right singular vector makes `r` the largest singular value of `x`. -/
theorem rotational_bound_normalForm {x p : Fin 3 → EuclideanSpace ℝ ι} {e f : Fin m → EuclideanSpace ℝ ι}
    {lam : Fin m → ℝ} (h : NormalForm x p e f lam) (n : Fin 3 → ℝ) (hn : ∑ a, n a ^ 2 = 1)
    (top : Fin m) (htop : ∀ k, lam k ≤ lam top) :
    Real.sqrt 2 * ‖∑ b, n b • x b‖ * (∑ k, lam k - lam top) ≤ energy x p := by
  have := rotational_bound x p n hn e f h.planes (lam top) (h.nonneg top)
    (fun v w hv hw _ => h.ang_le (lam top) htop (h.nonneg top) v w hv hw)
  simpa only [h.ang_plane] using this

/-- Three planes, `lam 0` the largest: `√2 r (λ₂ + λ₃) ≤ E`. -/
theorem rotational_bound_three {x p : Fin 3 → EuclideanSpace ℝ ι} {e f : Fin 3 → EuclideanSpace ℝ ι}
    {lam : Fin 3 → ℝ} (h : NormalForm x p e f lam) (n : Fin 3 → ℝ) (hn : ∑ a, n a ^ 2 = 1)
    (h1 : lam 1 ≤ lam 0) (h2 : lam 2 ≤ lam 1) :
    Real.sqrt 2 * ‖∑ b, n b • x b‖ * (lam 1 + lam 2) ≤ energy x p := by
  have := rotational_bound_normalForm h n hn 0 (fun k => by fin_cases k <;> simp <;> linarith)
  have hl : ∑ k, lam k - lam 0 = lam 1 + lam 2 := by rw [Fin.sum_univ_three]; ring
  rwa [hl] at this

/-! Sharpness. -/

/-- Unit coordinate vector of `ℝ⁹`. -/
def ε (i : Fin 9) : EuclideanSpace ℝ (Fin 9) := EuclideanSpace.single i 1

theorem inner_ε (i j : Fin 9) : ⟪ε i, ε j⟫ = if i = j then 1 else 0 := by
  simp [ε, EuclideanSpace.inner_single_left]

/-- Position of the sharpness family, `d > 0`. -/
def xs (d : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 9) := ![ε 0, d • ε 1, d • ε 2]
/-- Momentum of the sharpness family. -/
def ps (d : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 9) :=
  ![(Real.sqrt 2 * d ^ 2) • ε 3, (Real.sqrt 2 * d) • ε 4, (Real.sqrt 2 * d) • ε 5]

theorem sharp_normalForm (d : ℝ) :
    NormalForm (xs d) (ps d) ![ε 0, ε 1, ε 2] ![ε 3, ε 4, ε 5] (fun _ => Real.sqrt 2 * d ^ 2) where
  planes := by
    constructor
    · intro j k; fin_cases j <;> fin_cases k <;> simp [-inner_self_eq_norm_sq_to_K, inner_ε]
    · intro j k; fin_cases j <;> fin_cases k <;> simp [-inner_self_eq_norm_sq_to_K, inner_ε]
    · intro j k; fin_cases j <;> fin_cases k <;> simp [inner_ε]
  nonneg := fun _ => by positivity
  form := fun v w => by
    simp only [ang, xs, ps, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      real_inner_smul_left]
    ring

theorem sharp_energy (d : ℝ) : energy (xs d) (ps d) = 4 * d ^ 2 + 2 * d ^ 4 := by
  have hn : ∀ (c : ℝ) (i : Fin 9), ‖c • ε i‖ ^ 2 = c ^ 2 := fun c i => by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, inner_ε]; simp; ring
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hV : potential (xs d) = 2 * d ^ 2 + d ^ 4 := by
    simp [potential, xs, ε, Fin.sum_univ_succ]
    ring
  rw [energy, hV]
  simp only [ps, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hn, mul_pow, h2]
  ring

/-- No constant larger than `√2` works, already in nine dimensions with all three plane momenta equal. -/
theorem rotational_bound_sharp (c : ℝ) (hc : Real.sqrt 2 < c) :
    ∃ (x p : Fin 3 → EuclideanSpace ℝ (Fin 9)) (e f : Fin 3 → EuclideanSpace ℝ (Fin 9)) (lam : Fin 3 → ℝ)
      (n : Fin 3 → ℝ), NormalForm x p e f lam ∧ ∑ a, n a ^ 2 = 1 ∧ lam 1 ≤ lam 0 ∧ lam 2 ≤ lam 1 ∧
      energy x p < c * ‖∑ b, n b • x b‖ * (lam 1 + lam 2) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set d := Real.sqrt (Real.sqrt 2 * (c - Real.sqrt 2) / 2) with hd
  have hpos : 0 < Real.sqrt 2 * (c - Real.sqrt 2) / 2 := by
    have : 0 < c - Real.sqrt 2 := by linarith
    positivity
  have hd2 : d ^ 2 = Real.sqrt 2 * (c - Real.sqrt 2) / 2 := Real.sq_sqrt hpos.le
  refine ⟨xs d, ps d, _, _, _, ![1, 0, 0], sharp_normalForm d, by simp [Fin.sum_univ_three], le_rfl, le_rfl, ?_⟩
  have hu : ‖∑ b, (![1, 0, 0] : Fin 3 → ℝ) b • xs d b‖ = 1 := by
    simp [Fin.sum_univ_three, xs, ε]
  rw [hu, sharp_energy]
  have hd0 : 0 < d ^ 2 := by rw [hd2]; exact hpos
  have : c * 1 * (Real.sqrt 2 * d ^ 2 + Real.sqrt 2 * d ^ 2) - (4 * d ^ 2 + 2 * d ^ 4) = 2 * d ^ 2 * d ^ 2 := by
    have h4 : c * Real.sqrt 2 = 2 * d ^ 2 + 2 := by rw [hd2]; linear_combination h2
    linear_combination 2 * d ^ 2 * h4
  nlinarith [mul_pos hd0 hd0]

end Main

#print axioms wedge_cauchy
#print axioms rotational_bound
#print axioms normalForm_card_le_three
#print axioms rotational_bound_normalForm
#print axioms rotational_bound_three
#print axioms rotational_bound_sharp

end
end FCP.RotationalEnergyBound
