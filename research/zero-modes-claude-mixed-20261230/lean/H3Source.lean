import H3Algebra
import PhiSource

/-! LOCAL CANDIDATE, not qualified. The literal `H₃` source at a diagonal point.

* `tensor_diag`: at `x_{ia} = X_a δ(i, sp a)` the literal ordered tensor is the spatial trace insertion of
  `W_{abc}(k)`, supported on `δ_ab t_{ac}` and its permutations, `t_{dc} = X_c (10 X_d² − 2 s − 4 X_c²)`;
* `contraction_eq`: the literal contraction is `Σ_{c,d} t_{dc} (M₃(d,d,c) + M₃(d,c,d) + M₃(c,d,d))` at `k = sp c`;
* `contraction_apply`: if the traceless bilinears `Σ_i (K_{ic}² − K_{id}²)`, `Σ_i {K_{ic}, K_{id}}` kill `w`, then
  the contraction of `w` is `−(3/2) Σ_c Σ_{d ≠ c} t_{dc} Λ_{cd} w`. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.H3Source
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.CarBilinear FCP.ColourSpin FCP.CasimirAlgebra FCP.LiteralGenerators FCP.FieldPackage
open FCP.TriangleGauge (sp)
open Finset

open private h3Contraction traceInsertion delta swapTensor colorSymmetricCube from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores

/-- Coefficients of the trace. -/
def tc (X : Fin 3 → ℝ) (d c : Fin 3) : ℝ := X c * (10 * X d ^ 2 - 2 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - 4 * X c ^ 2)
def dl (a b : Fin 3) : ℝ := if a = b then 1 else 0
/-- The spatial trace of the colour-traceless part. -/
def Wt (X : Fin 3 → ℝ) (a b c : Fin 3) (k : Fin 9) : ℝ :=
  dl a b * (if k = sp c then tc X a c else 0) + dl a c * (if k = sp b then tc X a b else 0) + dl b c * (if k = sp a then tc X b a else 0)

section Tensor
variable (X : Fin 3 → ℝ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then X a else 0)
include hx

theorem gram_diag (a b : Fin 3) : ∑ l, x l a * x l b = if a = b then X a ^ 2 else 0 := by
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  simp only [hx, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, sq]
  · rw [ite_eq_right fun e => h (inj _ _ e), ite_eq_right h, mul_zero]

theorem cube_trace (a b c : Fin 3) (k : Fin 9) : ∑ l, colorSymmetricCube x a b c (l, l, k) =
    2 * ((if a = b then X a ^ 2 else 0) * x k c + (if a = c then X a ^ 2 else 0) * x k b + (if b = c then X b ^ 2 else 0) * x k a) := by
  rw [← gram_diag X x hx a b, ← gram_diag X x hx a c, ← gram_diag X x hx b c]
  simp only [sum_mul, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun l _ => by simp only [colorSymmetricCube]; ring

theorem trace_diag (a b c : Fin 3) (k : Fin 9) : ∑ l, ((5 : ℝ) • colorSymmetricCube x - traceInsertion (colorSymmetricCube x)) a b c (l, l, k) = Wt X a b c k := by
  have e : ∀ l, ((5 : ℝ) • colorSymmetricCube x - traceInsertion (colorSymmetricCube x)) a b c (l, l, k) =
      5 * colorSymmetricCube x a b c (l, l, k) - (dl a b * ∑ d, colorSymmetricCube x d d c (l, l, k) + dl a c * ∑ d, colorSymmetricCube x d d b (l, l, k) + dl b c * ∑ d, colorSymmetricCube x d d a (l, l, k)) := fun l => rfl
  simp only [e]
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_comm, sum_comm (f := fun l d => colorSymmetricCube x d d b (l, l, k)), sum_comm (f := fun l d => colorSymmetricCube x d d a (l, l, k))]
  simp only [cube_trace X x hx, Fin.sum_univ_three, hx]
  unfold Wt tc dl
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring_nf <;> split_ifs <;> ring

/-- **The literal ordered tensor at a diagonal point.** -/
theorem tensor_diag (a b c : Fin 3) (i j k : Fin 9) : orderedH3Tensor x a b c (i, j, k) =
    (if i = j then 1 else 0) * Wt X a b c k + (if i = k then 1 else 0) * Wt X a b c j + (if j = k then 1 else 0) * Wt X a b c i := by
  rw [← trace_diag X x hx, ← trace_diag X x hx, ← trace_diag X x hx]; rfl
end Tensor

section Ring
variable {A : Type*} [Ring A] [Algebra ℝ A] (K : Fin 3 → Fin 9 → A)
/-- The three positions of the paired label. -/
def M3 (a b c : Fin 3) (k : Fin 9) : A := ∑ i, (K a i * K b i * K c k + K a i * K b k * K c i + K a k * K b i * K c i)

theorem col1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Type*} [AddCommGroup M] [Module ℝ M] (w : κ → ℝ) (F : ι → ι → κ → M) :
    ∑ i, ∑ j, ∑ k, ((if i = j then (1 : ℝ) else 0) * w k) • F i j k = ∑ k, ∑ i, w k • F i i k := by
  rw [sum_comm (s := (univ : Finset κ))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ h => sum_eq_zero fun k _ => by rw [ite_eq_right (Ne.symm h), zero_mul, zero_smul]) (fun h => absurd (mem_univ _) h)]
  exact sum_congr rfl fun k _ => by rw [ite_eq_left rfl, one_mul]
theorem contraction_W (T : Fin 3 → Fin 3 → Fin 3 → SpaceIndex × SpaceIndex × SpaceIndex → ℝ) (w : Fin 3 → Fin 3 → Fin 3 → Fin 9 → ℝ)
    (h : ∀ a b c i j k, T a b c (i, j, k) = (if i = j then 1 else 0) * w a b c k + (if i = k then 1 else 0) * w a b c j + (if j = k then 1 else 0) * w a b c i) :
    h3Contraction K T = ∑ a, ∑ b, ∑ c, ∑ k, w a b c k • M3 K a b c k := by
  unfold h3Contraction M3
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [h, add_smul, sum_add_distrib, smul_add, smul_sum]
  have h2 : ∑ i, ∑ j, ∑ k, ((if i = k then (1 : ℝ) else 0) * w a b c j) • (K a i * K b j * K c k) = ∑ j, ∑ i, w a b c j • (K a i * K b j * K c i) := by
    rw [← col1 (w a b c) fun i k j => K a i * K b j * K c k]; exact sum_congr rfl fun i _ => sum_comm
  have h3 : ∑ i, ∑ j, ∑ k, ((if j = k then (1 : ℝ) else 0) * w a b c i) • (K a i * K b j * K c k) = ∑ i, ∑ j, w a b c i • (K a i * K b j * K c j) := by
    rw [← col1 (w a b c) fun j k i => K a i * K b j * K c k]
    exact (sum_comm.trans (sum_congr rfl fun j _ => sum_comm))
  rw [col1 (w a b c) fun i j k => K a i * K b j * K c k, h2, h3]

theorem col2 {M : Type*} [AddCommGroup M] [Module ℝ M] (t : Fin 3 → Fin 3 → ℝ) (F : Fin 3 → Fin 3 → Fin 3 → Fin 9 → M) :
    ∑ a, ∑ b, ∑ c, ∑ k, ((if a = b then (1 : ℝ) else 0) * (if k = sp c then t a c else 0)) • F a b c k = ∑ c, ∑ a, t a c • F a a c (sp c) := by
  rw [sum_comm (f := fun c a => t a c • F a a c (sp c))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a (fun j _ h => sum_eq_zero fun c _ => sum_eq_zero fun k _ => by rw [ite_eq_right (Ne.symm h), zero_mul, zero_smul]) (fun h => absurd (mem_univ _) h)]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single (sp c) (fun j _ h => by rw [ite_eq_right h, mul_zero, zero_smul]) (fun h => absurd (mem_univ _) h), ite_eq_left rfl, ite_eq_left rfl, one_mul]

theorem contraction_eq (X : Fin 3 → ℝ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then X a else 0) :
    h3Contraction K (orderedH3Tensor x) = ∑ c, ∑ d, tc X d c • (M3 K d d c (sp c) + M3 K d c d (sp c) + M3 K c d d (sp c)) := by
  rw [contraction_W K _ _ (tensor_diag X x hx)]
  unfold Wt dl
  simp only [add_smul, sum_add_distrib, smul_add]
  have h2 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ k : Fin 9, ((if a = c then (1 : ℝ) else 0) * (if k = sp b then tc X a b else 0)) • M3 K a b c k = ∑ b, ∑ a, tc X a b • M3 K a b a (sp b) := by
    rw [← col2 (tc X) fun a c b k => M3 K a b c k]; exact sum_congr rfl fun a _ => sum_comm
  have h3 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ k : Fin 9, ((if b = c then (1 : ℝ) else 0) * (if k = sp a then tc X b a else 0)) • M3 K a b c k = ∑ a, ∑ b, tc X b a • M3 K a b b (sp a) := by
    rw [← col2 (tc X) fun b c a k => M3 K a b c k]
    exact (sum_comm.trans (sum_congr rfl fun b _ => sum_comm))
  rw [col2 (tc X) fun a b c k => M3 K a b c k, h2, h3]
end Ring

/-- The nine coefficients of a colour sum to zero, the diagonal one counted three times. -/
theorem tc_zero (X : Fin 3 → ℝ) (c : Fin 3) : 2 * tc X c c + ∑ d, tc X d c = 0 := by
  rw [Fin.sum_univ_three]; unfold tc; fin_cases c <;> simp <;> ring

/-! ### On a vector -/
section Vector
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- One term of the left ordering. -/
def rr (T : Idx → V →L[ℂ] V) (c d : Fin 3) (k i : Fin 9) (w : V) : V :=
  Kv T (i, c) (Kv T (i, c) (Kv T (k, c) w)) - Kv T (i, d) (Kv T (i, d) (Kv T (k, c) w)) - (Kv T (i, c) (Kv T (i, d) (Kv T (k, d) w)) + Kv T (i, d) (Kv T (i, c) (Kv T (k, d) w)))
def dd (T : Idx → V →L[ℂ] V) (c d : Fin 3) (i : Fin 9) (w : V) : V := Kv T (i, c) (Kv T (i, c) w) - Kv T (i, d) (Kv T (i, d) w)
def ee (T : Idx → V →L[ℂ] V) (c d : Fin 3) (i : Fin 9) (w : V) : V := Kv T (i, c) (Kv T (i, d) w) + Kv T (i, d) (Kv T (i, c) w)

theorem Kv_add (T : Idx → V →L[ℂ] V) (p) (u w : V) : Kv T p (u + w) = Kv T p u + Kv T p w := by
  unfold Kv; exact map_add _ _ _
theorem Kv_sub (T : Idx → V →L[ℂ] V) (p) (u w : V) : Kv T p (u - w) = Kv T p u - Kv T p w := by
  unfold Kv; exact map_sub _ _ _
theorem Kv_sum {ι : Type*} (s : Finset ι) (T : Idx → V →L[ℂ] V) (p) (f : ι → V) : Kv T p (∑ i ∈ s, f i) = ∑ i ∈ s, Kv T p (f i) := by
  unfold Kv; exact map_sum _ _ _
theorem Kv_zero (T : Idx → V →L[ℂ] V) (p) : Kv T p 0 = 0 := by
  unfold Kv; exact map_zero _

/-- The three positions on a vector. -/
def m3 (T : Idx → V →L[ℂ] V) (a b c : Fin 3) (k : Fin 9) (w : V) : V :=
  ∑ i, (Kv T (i, a) (Kv T (i, b) (Kv T (k, c) w)) + Kv T (i, a) (Kv T (k, b) (Kv T (i, c) w)) + Kv T (k, a) (Kv T (i, b) (Kv T (i, c) w)))

/-- The mean of the outer orderings, on a vector, for any family of linear maps. -/
theorem mid_apply (κ : Fin 9 × Fin 3 → Module.End ℂ V) (i k : Fin 9) (c d : Fin 3)
    (h : FCP.H3Algebra.Mid κ i k c d) (F : Fin 9 × Fin 3 → V → V) (hF : ∀ p u, κ p u = F p u) (w : V) :
    (2 : ℂ) • (F (i, c) (F (k, c) (F (i, c) w)) - F (i, d) (F (k, d) (F (i, c) w)) - F (i, d) (F (k, c) (F (i, d) w)) - F (i, c) (F (k, d) (F (i, d) w))) =
      (F (i, c) (F (i, c) (F (k, c) w)) - F (i, d) (F (i, d) (F (k, c) w)) - (F (i, c) (F (i, d) (F (k, d) w)) + F (i, d) (F (i, c) (F (k, d) w)))) +
      (F (k, c) (F (i, c) (F (i, c) w) - F (i, d) (F (i, d) w)) - F (k, d) (F (i, c) (F (i, d) w) + F (i, d) (F (i, c) w))) := by
  have := congrArg (fun L : Module.End ℂ V => L w) h
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, hF] at this
  rw [two_smul]; exact this

theorem m3_harmonic {T : Idx → V →L[ℂ] V} (hT : Maj T) {c d : Fin 3} (h : c ≠ d) (k : Fin 9) (w : V) (hD : ∑ i, dd T c d i w = 0) (hE : ∑ i, ee T c d i w = 0) :
    m3 T c c c k w - (m3 T d d c k w + m3 T d c d k w + m3 T c d d k w) = (3 / 2 : ℂ) • ∑ i, rr T c d k i w := by
  have q' (i : Fin 9) : (2 : ℂ) • (Kv T (i, c) (Kv T (k, c) (Kv T (i, c) w)) - Kv T (i, d) (Kv T (k, d) (Kv T (i, c) w)) - Kv T (i, d) (Kv T (k, c) (Kv T (i, d) w)) - Kv T (i, c) (Kv T (k, d) (Kv T (i, d) w))) =
      rr T c d k i w + (Kv T (k, c) (dd T c d i w) - Kv T (k, d) (ee T c d i w)) := by
    unfold rr dd ee; exact mid_apply (K (lin T)) i k c d (FCP.H3Algebra.middle' (car_lin hT.car) i k h) (Kv T) (fun _ _ => rfl) w
  have r0 : ∑ i, (Kv T (k, c) (dd T c d i w) - Kv T (k, d) (ee T c d i w)) = 0 := by
    rw [sum_sub_distrib, ← Kv_sum, ← Kv_sum, hD, hE, Kv_zero, Kv_zero, sub_zero]
  have mm : (2 : ℂ) • ∑ i, (Kv T (i, c) (Kv T (k, c) (Kv T (i, c) w)) - Kv T (i, d) (Kv T (k, d) (Kv T (i, c) w)) - Kv T (i, d) (Kv T (k, c) (Kv T (i, d) w)) - Kv T (i, c) (Kv T (k, d) (Kv T (i, d) w))) = ∑ i, rr T c d k i w := by
    rw [smul_sum]; simp only [q']; rw [sum_add_distrib, r0, add_zero]
  have e : m3 T c c c k w - (m3 T d d c k w + m3 T d c d k w + m3 T c d d k w) = ∑ i, rr T c d k i w +
      ∑ i, (Kv T (i, c) (Kv T (k, c) (Kv T (i, c) w)) - Kv T (i, d) (Kv T (k, d) (Kv T (i, c) w)) - Kv T (i, d) (Kv T (k, c) (Kv T (i, d) w)) - Kv T (i, c) (Kv T (k, d) (Kv T (i, d) w))) +
        ∑ i, (Kv T (k, c) (dd T c d i w) - Kv T (k, d) (ee T c d i w)) := by
    unfold m3 rr dd ee
    simp only [← sum_add_distrib, ← sum_sub_distrib, Kv_sub, Kv_add]
    exact sum_congr rfl fun i _ => by abel
  rw [e, r0, add_zero, ← mm, smul_smul, ← one_smul ℂ (∑ i, (Kv T (i, c) _ - _ - _ - _)), smul_smul, smul_smul, ← add_smul]
  congr 1; norm_num

/-- **The contraction on a vector killed by the traceless bilinears.** -/
theorem contraction_apply {T : Idx → V →L[ℂ] V} (hT : Maj T) (X : Fin 3 → ℝ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then X a else 0) (w : V)
    (hD : ∀ c d : Fin 3, c ≠ d → ∑ i, dd T c d i w = 0) (hE : ∀ c d : Fin 3, c ≠ d → ∑ i, ee T c d i w = 0) :
    h3Contraction (fun a i => (KC T (i, a)).restrictScalars ℝ) (orderedH3Tensor x) w = -(3 / 2 : ℝ) • ∑ c, ∑ d, (if d = c then 0 else tc X d c) • ∑ i, rr T c d (sp c) i w := by
  have a (a b c : Fin 3) (k : Fin 9) : M3 (fun a i => (KC T (i, a)).restrictScalars ℝ) a b c k w = m3 T a b c k w := by
    have kk (p) (u : V) : ((KC T p).restrictScalars ℝ) u = Kv T p u := FCP.LowRecords.KC_Kv T p u
    unfold M3 m3
    rw [_root_.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [_root_.add_apply, mul_apply_eq_comp, kk]
  rw [contraction_eq _ X x hx, _root_.sum_apply, smul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [_root_.sum_apply]
  simp only [_root_.smul_apply, _root_.add_apply, a]
  have z := tc_zero X c
  have s : ∑ d, tc X d c • (m3 T d d c (sp c) w + m3 T d c d (sp c) w + m3 T c d d (sp c) w) = ∑ d, tc X d c • (m3 T d d c (sp c) w + m3 T d c d (sp c) w + m3 T c d d (sp c) w - m3 T c c c (sp c) w) - (2 * tc X c c) • m3 T c c c (sp c) w := by
    simp only [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, show ∑ d, tc X d c = -(2 * tc X c c) by linarith, neg_smul]; abel
  rw [s, ← add_sum_erase _ _ (mem_univ c), smul_sum, ← add_sum_erase univ (fun d => -(3 / 2 : ℝ) • (if d = c then 0 else tc X d c) • ∑ i, rr T c d (sp c) i w) (mem_univ c)]
  have r : ∀ d ∈ univ.erase c, tc X d c • (m3 T d d c (sp c) w + m3 T d c d (sp c) w + m3 T c d d (sp c) w - m3 T c c c (sp c) w) = -(3 / 2 : ℝ) • (if d = c then 0 else tc X d c) • ∑ i, rr T c d (sp c) i w := fun d hd => by
    have hd := ne_of_mem_erase hd
    rw [ite_eq_right hd, ← neg_sub, m3_harmonic hT (Ne.symm hd) (sp c) w (hD c d (Ne.symm hd)) (hE c d (Ne.symm hd)), smul_comm (-(3 / 2 : ℝ)), neg_smul]
    refine congrArg (fun y => tc X d c • -y) ?_
    rw [← Complex.coe_smul]; push_cast; rfl
  rw [sum_congr rfl r, ite_eq_left rfl, zero_smul, smul_zero, zero_add]
  have c0 : tc X c c • (m3 T c c c (sp c) w + m3 T c c c (sp c) w + m3 T c c c (sp c) w - m3 T c c c (sp c) w) = (2 * tc X c c) • m3 T c c c (sp c) w := by
    rw [mul_comm, mul_smul]; congr 1; rw [two_smul]; abel
  rw [c0]; abel
end Vector

#print axioms tensor_diag
#print axioms contraction_apply
end
end FCP.H3Source
