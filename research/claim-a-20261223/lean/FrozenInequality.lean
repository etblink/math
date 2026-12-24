import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-! LOCAL CANDIDATE, not qualified. The operator inequality behind the frozen bound, at an abstract carrier.

`D` is a space of test functions with a linear map `e` to an inner product space `E` (in the application: restriction to a slice).
Operators act on `D` and are symmetric with respect to `e`. Three parts:
* one coordinate: `ω ‖f‖² ≤ ‖p f‖² + ω² ‖z f‖²`;
* one plane: `2ω ‖f‖² + 2ω ⟨f, (z_i p_j - z_j p_i) f⟩ ≤ ‖p_i f‖² + ‖p_j f‖² + ω² (‖z_i f‖² + ‖z_j f‖²)`;
* Majoranas: for a sum of Hermitian projections `P`, `-tr P ‖f‖² ≤ Σ (P - Pᵀ)_rs ⟨θ_r f, θ_s f⟩`.
No spectra are used. No statement about the Hamiltonian. -/
set_option autoImplicit false

namespace FCP.FrozenInequality
open Finset
variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : D →ₗ[ℂ] E)

/-- `T` is symmetric with respect to `e`. -/
def Sym (T : D →ₗ[ℂ] D) : Prop := ∀ f g, inner ℂ (e (T f)) (e g) = inner ℂ (e f) (e (T g))

variable {e}

/-- `Im ⟨p f, z f⟩ = -½ ‖f‖²` for a canonical pair. -/
theorem canonical_im {p z : D →ₗ[ℂ] D} (hp : Sym e p) (hz : Sym e z) (f : D)
    (hc : p (z f) - z (p f) = (-Complex.I) • f) : (inner ℂ (e (p f)) (e (z f))).im = -(1 / 2) * ‖e f‖ ^ 2 := by
  have h1 : inner ℂ (e (p f)) (e (z f)) - inner ℂ (e (z f)) (e (p f)) = (-Complex.I) * ((‖e f‖ ^ 2 : ℝ) : ℂ) := by
    rw [hp, hz, ← inner_sub_right, ← map_sub, hc, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 := congrArg Complex.im h1
  rw [← inner_conj_symm (e (z f)) (e (p f))] at h2
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im] at h2
  linarith

/-- Commuting symmetric operators have a real pairing. -/
theorem commuting_im {a b : D →ₗ[ℂ] D} (ha : Sym e a) (hb : Sym e b) (f : D) (hc : a (b f) = b (a f)) :
    (inner ℂ (e (a f)) (e (b f))).im = 0 := by
  have h1 : inner ℂ (e (a f)) (e (b f)) = inner ℂ (e (b f)) (e (a f)) := by rw [ha, hb, hc]
  have h2 := congrArg Complex.im h1
  rw [← inner_conj_symm (e (b f)) (e (a f)), Complex.conj_im] at h2
  linarith

theorem coordinate_bound {p z : D →ₗ[ℂ] D} (hp : Sym e p) (hz : Sym e z) (ω : ℝ) (f : D)
    (hc : p (z f) - z (p f) = (-Complex.I) • f) : ω * ‖e f‖ ^ 2 ≤ ‖e (p f)‖ ^ 2 + ω ^ 2 * ‖e (z f)‖ ^ 2 := by
  have h := sq_nonneg ‖e (p f) + (-(ω : ℂ) * Complex.I) • e (z f)‖
  rw [@norm_add_sq ℂ, norm_smul, inner_smul_right] at h
  have i1 := canonical_im hp hz f hc
  have n1 : ‖-(ω : ℂ) * Complex.I‖ = |ω| := by simp
  rw [n1, mul_pow, sq_abs] at h
  have r1 : RCLike.re (-(ω : ℂ) * Complex.I * inner ℂ (e (p f)) (e (z f))) = ω * (inner ℂ (e (p f)) (e (z f))).im := by
    simp [Complex.mul_re]
  rw [r1, i1] at h
  nlinarith

theorem plane_bound {pi pj zi zj : D →ₗ[ℂ] D} (hpi : Sym e pi) (hpj : Sym e pj) (hzi : Sym e zi) (hzj : Sym e zj) (ω : ℝ) (f : D)
    (hci : pi (zi f) - zi (pi f) = (-Complex.I) • f) (hcj : pj (zj f) - zj (pj f) = (-Complex.I) • f)
    (hpp : pi (pj f) = pj (pi f)) (hzz : zj (zi f) = zi (zj f)) :
    2 * ω * ‖e f‖ ^ 2 + 2 * ω * (inner ℂ (e f) (e (zi (pj f) - zj (pi f)))).re ≤
      ‖e (pi f)‖ ^ 2 + ‖e (pj f)‖ ^ 2 + ω ^ 2 * (‖e (zi f)‖ ^ 2 + ‖e (zj f)‖ ^ 2) := by
  have hri : inner ℂ (e f) (e (zi (pj f))) = inner ℂ (e (zi f)) (e (pj f)) := (hzi _ _).symm
  have hrj : inner ℂ (e f) (e (zj (pi f))) = inner ℂ (e (zj f)) (e (pi f)) := (hzj _ _).symm
  have k1 := canonical_im hpi hzi f hci
  have k2 := canonical_im hpj hzj f hcj
  have k3 := commuting_im hpi hpj f hpp
  have k4 := commuting_im hzj hzi f hzz
  rw [map_sub, inner_sub_right, hri, hrj, Complex.sub_re]
  generalize e (pi f) = a at *
  generalize e (pj f) = b at *
  generalize e (zi f) = c at *
  generalize e (zj f) = d at *
  have h : 0 ≤ (inner ℂ (a + (ω : ℂ) • d + Complex.I • (b - (ω : ℂ) • c)) (a + (ω : ℂ) • d + Complex.I • (b - (ω : ℂ) • c))).re :=
    inner_self_nonneg (𝕜 := ℂ)
  have sa : (inner ℂ a a).re = ‖a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) a
  have sb : (inner ℂ b b).re = ‖b‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) b
  have sc : (inner ℂ c c).re = ‖c‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) c
  have sd : (inner ℂ d d).re = ‖d‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) d
  have ab : inner ℂ b a = (starRingEnd ℂ) (inner ℂ a b) := (inner_conj_symm b a).symm
  have ac : inner ℂ c a = (starRingEnd ℂ) (inner ℂ a c) := (inner_conj_symm c a).symm
  have ad : inner ℂ d a = (starRingEnd ℂ) (inner ℂ a d) := (inner_conj_symm d a).symm
  have bc : inner ℂ c b = (starRingEnd ℂ) (inner ℂ b c) := (inner_conj_symm c b).symm
  have bd : inner ℂ d b = (starRingEnd ℂ) (inner ℂ b d) := (inner_conj_symm d b).symm
  have cd : inner ℂ c d = (starRingEnd ℂ) (inner ℂ d c) := (inner_conj_symm c d).symm
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ab, ac, ad, bc, bd,
    cd, Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
    Complex.sub_im, Complex.mul_im, sa, sb, sc, sd, k1, k2, k3, k4] at h ⊢
  nlinarith

/-! ### Majoranas. -/
section Majorana
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- `Σ A_rs ⟨θ_r f, θ_s f⟩`. -/
noncomputable def quad (e : D →ₗ[ℂ] E) (θ : R → D →ₗ[ℂ] D) (f : D) : Matrix R R ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ r, ∑ s, A r s * inner ℂ (e (θ r f)) (e (θ s f))
  map_add' A B := by simp only [Matrix.add_apply, add_mul, sum_add_distrib]
  map_smul' c A := by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply]

omit [DecidableEq R] in
theorem quad_projection_nonneg (θ : R → D →ₗ[ℂ] D) (f : D) (P : Matrix R R ℂ) (h1 : P.IsHermitian) (h2 : P * P = P) :
    0 ≤ (quad e θ f P).re := by
  have h : quad e θ f P = ∑ k, inner ℂ (∑ r, P k r • e (θ r f)) (∑ s, P k s • e (θ s f)) := by
    have hk : ∀ k, inner ℂ (∑ r, P k r • e (θ r f)) (∑ s, P k s • e (θ s f)) =
        ∑ r, ∑ s, (starRingEnd ℂ) (P k r) * P k s * inner ℂ (e (θ r f)) (e (θ s f)) := fun k => by
      rw [sum_inner]
      refine sum_congr rfl fun r _ => ?_
      rw [inner_sum]
      exact sum_congr rfl fun s _ => by rw [inner_smul_left, inner_smul_right, mul_assoc]
    simp only [hk]
    rw [sum_comm]
    change ∑ r, ∑ s, P r s * inner ℂ (e (θ r f)) (e (θ s f)) = _
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    have hP : P r s = ∑ k, (starRingEnd ℂ) (P k r) * P k s := by
      conv_lhs => rw [← h2, Matrix.mul_apply]
      exact sum_congr rfl fun k _ => by rw [← h1.apply r k]; rfl
    rw [hP, sum_mul]
  rw [h, Complex.re_sum]
  exact sum_nonneg fun k _ => inner_self_nonneg (𝕜 := ℂ)

theorem quad_transpose {θ : R → D →ₗ[ℂ] D} (hs : ∀ r, Sym e (θ r)) (f : D)
    (car : ∀ r s, θ r (θ s f) + θ s (θ r f) = if r = s then f else 0) (P : Matrix R R ℂ) :
    quad e θ f P + quad e θ f P.transpose = P.trace * ((‖e f‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : quad e θ f P.transpose = ∑ r, ∑ s, P r s * inner ℂ (e (θ s f)) (e (θ r f)) := by
    change ∑ r, ∑ s, P s r * inner ℂ (e (θ r f)) (e (θ s f)) = _
    exact sum_comm
  rw [h1]
  change ∑ r, ∑ s, P r s * inner ℂ (e (θ r f)) (e (θ s f)) + _ = _
  rw [← sum_add_distrib, Matrix.trace, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_add_distrib]
  have h2 : ∀ s, P r s * inner ℂ (e (θ r f)) (e (θ s f)) + P r s * inner ℂ (e (θ s f)) (e (θ r f)) =
      if r = s then P r s * ((‖e f‖ ^ 2 : ℝ) : ℂ) else 0 := fun s => by
    rw [← mul_add, hs r, hs s, ← inner_add_right, ← map_add, car]
    split_ifs
    · rw [inner_self_eq_norm_sq_to_K]; norm_cast
    · rw [map_zero, inner_zero_right, mul_zero]
  simp only [h2, sum_ite_eq, mem_univ, ite_true, Matrix.diag_apply]

/-- `-tr P ‖f‖² ≤ quad (P - Pᵀ)`, `P` with nonnegative form. -/
theorem quad_antisymmetric_bound {θ : R → D →ₗ[ℂ] D} (hs : ∀ r, Sym e (θ r)) (f : D)
    (car : ∀ r s, θ r (θ s f) + θ s (θ r f) = if r = s then f else 0) (P : Matrix R R ℂ) (hP : 0 ≤ (quad e θ f P).re) (t : ℝ)
    (ht : P.trace = (t : ℂ)) : -t * ‖e f‖ ^ 2 ≤ (quad e θ f (P - P.transpose)).re := by
  have h := congrArg Complex.re (quad_transpose hs f car P)
  rw [ht, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.add_re] at h
  rw [map_sub, Complex.sub_re]
  linarith

/-- The one-body matrices of the frozen problem: `β` the heavy coupling, `l` the light projection, `σ₁, σ₂` twice the spins of two planes. -/
structure OneBody (β l σ₁ σ₂ : Matrix R R ℂ) : Prop where
  hβ : β.IsHermitian
  hl : l.IsHermitian
  h1 : σ₁.IsHermitian
  h2 : σ₂.IsHermitian
  tβ : β.transpose = -β
  tl : l.transpose = l
  t1 : σ₁.transpose = -σ₁
  t2 : σ₂.transpose = -σ₂
  sβ : β * β = 1 - l
  sl : l * l = l
  s1 : σ₁ * σ₁ = 1
  s2 : σ₂ * σ₂ = 1
  c12 : σ₁ * σ₂ = σ₂ * σ₁
  cβ1 : β * σ₁ = σ₁ * β
  cβ2 : β * σ₂ = σ₂ * β
  cl1 : l * σ₁ = σ₁ * l
  cl2 : l * σ₂ = σ₂ * l
  βl : β * l = 0
  lβ : l * β = 0

/-- Hermitian projection. -/
def Proj (A : Matrix R R ℂ) : Prop := A.IsHermitian ∧ A * A = A

omit [DecidableEq R] in
theorem Proj.mul {A B : Matrix R R ℂ} (hA : Proj A) (hB : Proj B) (h : A * B = B * A) : Proj (A * B) := by
  refine ⟨?_, ?_⟩
  · change (A * B).conjTranspose = A * B
    rw [Matrix.conjTranspose_mul, hA.1.eq, hB.1.eq, h]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, ← h, Matrix.mul_assoc, hB.2, ← Matrix.mul_assoc, hA.2]

omit [Fintype R] [DecidableEq R] in
theorem hermitian_half {A : Matrix R R ℂ} (h : A.IsHermitian) : ((1 / 2 : ℂ) • A).IsHermitian := by
  change ((1 / 2 : ℂ) • A).conjTranspose = _
  rw [Matrix.conjTranspose_smul, h.eq]
  norm_num

theorem proj_half {σ : Matrix R R ℂ} (h : σ.IsHermitian) (hs : σ * σ = 1) : Proj ((1 / 2 : ℂ) • (1 - σ)) := by
  refine ⟨hermitian_half (Matrix.isHermitian_one.sub h), ?_⟩
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hs]
  module

namespace OneBody
variable {β l σ₁ σ₂ : Matrix R R ℂ}

theorem proj_heavy (H : OneBody β l σ₁ σ₂) : Proj ((1 / 2 : ℂ) • (1 - l + β)) := by
  refine ⟨hermitian_half ((Matrix.isHermitian_one.sub H.hl).add H.hβ), ?_⟩
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, H.sβ, H.sl, H.βl, H.lβ]
  module

/-- The sum of projections. -/
noncomputable def P (β l σ₁ σ₂ : Matrix R R ℂ) : Matrix R R ℂ :=
  ((1 / 2 : ℂ) • (1 - l + β)) * ((1 / 2 : ℂ) • (1 - σ₁)) + ((1 / 2 : ℂ) • (1 - l + β)) * ((1 / 2 : ℂ) • (1 - σ₂)) +
    l * (((1 / 2 : ℂ) • (1 - σ₁)) * ((1 / 2 : ℂ) • (1 - σ₂)))

theorem P_nonneg (H : OneBody β l σ₁ σ₂) (θ : R → D →ₗ[ℂ] D) (f : D) : 0 ≤ (quad e θ f (P β l σ₁ σ₂)).re := by
  have comm : ∀ {σ : Matrix R R ℂ}, β * σ = σ * β → l * σ = σ * l →
      ((1 / 2 : ℂ) • (1 - l + β)) * ((1 / 2 : ℂ) • (1 - σ)) = ((1 / 2 : ℂ) • (1 - σ)) * ((1 / 2 : ℂ) • (1 - l + β)) := fun h1 h2 => by
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, h1, h2]
    module
  have p1 := proj_half H.h1 H.s1
  have p2 := proj_half H.h2 H.s2
  have p12 : Proj (((1 / 2 : ℂ) • (1 - σ₁)) * ((1 / 2 : ℂ) • (1 - σ₂))) := p1.mul p2 (by
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, H.c12]
    module)
  have q1 := H.proj_heavy.mul p1 (comm H.cβ1 H.cl1)
  have q2 := H.proj_heavy.mul p2 (comm H.cβ2 H.cl2)
  have q3 : Proj (l * (((1 / 2 : ℂ) • (1 - σ₁)) * ((1 / 2 : ℂ) • (1 - σ₂)))) := Proj.mul ⟨H.hl, H.sl⟩ p12 (by
    have e3 : l * (σ₁ * σ₂) = σ₁ * σ₂ * l := by rw [← mul_assoc, H.cl1, mul_assoc, H.cl2, mul_assoc]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, H.cl1, H.cl2, e3])
  unfold P
  rw [map_add, map_add, Complex.add_re, Complex.add_re]
  have a1 := quad_projection_nonneg (e := e) θ f _ q1.1 q1.2
  have a2 := quad_projection_nonneg (e := e) θ f _ q2.1 q2.2
  have a3 := quad_projection_nonneg (e := e) θ f _ q3.1 q3.2
  linarith

theorem P_sub (H : OneBody β l σ₁ σ₂) :
    P β l σ₁ σ₂ - (P β l σ₁ σ₂).transpose = β - (1 / 2 : ℂ) • (σ₁ + σ₂) := by
  have e3 : σ₂ * (l * σ₁) = l * (σ₁ * σ₂) := by rw [← mul_assoc, ← H.cl2, mul_assoc, ← H.c12]
  unfold P
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
    H.tβ, H.tl, H.t1, H.t2, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, one_mul, mul_one, neg_mul, mul_neg,
    sub_neg_eq_add, neg_neg, mul_assoc, ← H.cβ1, ← H.cβ2, ← H.cl1, ← H.cl2, e3]
  module

theorem P_trace (H : OneBody β l σ₁ σ₂) : (P β l σ₁ σ₂).trace =
    (1 / 2 : ℂ) * ((1 : Matrix R R ℂ).trace - l.trace) + (l.trace + (l * (σ₁ * σ₂)).trace) / 4 -
      ((β * σ₁).trace + (β * σ₂).trace) / 4 := by
  have z : ∀ A : Matrix R R ℂ, A.transpose = -A → A.trace = 0 := fun A h => by
    have h1 := Matrix.trace_transpose A
    rw [h, Matrix.trace_neg] at h1
    exact self_eq_neg.mp h1.symm
  have zσ : ∀ {σ : Matrix R R ℂ}, σ.transpose = -σ → l * σ = σ * l → (l * σ).trace = 0 := fun h1 h2 =>
    z _ (by rw [Matrix.transpose_mul, h1, H.tl, neg_mul, h2])
  unfold P
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, z β H.tβ, z σ₁ H.t1, z σ₂ H.t2, zσ H.t1 H.cl1, zσ H.t2 H.cl2]
  ring

end OneBody

/-- `⟨½(σ₁ + σ₂)⟩ - t ‖f‖² ≤ ⟨β⟩`, with `t` the trace of the sum of projections. -/
theorem fermion_bound {θ : R → D →ₗ[ℂ] D} (hs : ∀ r, Sym e (θ r)) (f : D)
    (car : ∀ r s, θ r (θ s f) + θ s (θ r f) = if r = s then f else 0) {β l σ₁ σ₂ : Matrix R R ℂ} (H : OneBody β l σ₁ σ₂) (t : ℝ)
    (ht : (OneBody.P β l σ₁ σ₂).trace = (t : ℂ)) :
    (quad e θ f ((1 / 2 : ℂ) • (σ₁ + σ₂))).re - t * ‖e f‖ ^ 2 ≤ (quad e θ f β).re := by
  have h := quad_antisymmetric_bound hs f car _ (H.P_nonneg θ f) t ht
  rw [H.P_sub, map_sub, Complex.sub_re] at h
  linarith
end Majorana

#print axioms coordinate_bound
#print axioms plane_bound
#print axioms quad_projection_nonneg
#print axioms quad_antisymmetric_bound
#print axioms OneBody.P_trace
#print axioms fermion_bound
end FCP.FrozenInequality
