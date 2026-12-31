import PointForm

/-! LOCAL CANDIDATE, not qualified. The literal cores are homogeneous polynomials in all 27 coordinates.

`HM A n`: functions of the configuration that are sums of products of `n` coordinates with values in `A`. The literal definitions of the field, `Φ` and
`H₃` are followed term by term (`fam_hm`), as in `CorePoly`, now without the restriction to diagonal points. **`hm_deriv`**: the derivative in a fixed
direction has degree `n - 1`. **`hm_diag`**: restriction to the diagonal points. `tau_mon`, `beta_mon`: the two totals of two cores are homogeneous on diagonal points. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.HomPoly
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.ReducedTrial FCP.DiagonalForm FCP.InvariantPowers FCP.LineRule FCP.GenAct FCP.BFSSFixed52ChargeIBP
open FCP.SeedMoments (lit)
open FCP.TriangleGauge (sp)

section Poly
variable {A : Type*} [AddCommGroup A] [Module ℝ A]
def HM (A : Type*) [AddCommGroup A] [Module ℝ A] : ℕ → Submodule ℝ (Es → A)
  | 0 => Submodule.span ℝ {f | ∃ a : A, f = fun _ => a}
  | n + 1 => Submodule.span ℝ {f | ∃ (d : Fin 9 × Fin 3) (g : Es → A), g ∈ HM A n ∧ f = fun x => x d • g x}
theorem hm_const (a : A) : (fun _ => a) ∈ HM A 0 := Submodule.subset_span ⟨a, rfl⟩
theorem hm_x (d : Fin 9 × Fin 3) {n : ℕ} {g : Es → A} (h : g ∈ HM A n) : (fun x => x d • g x) ∈ HM A (n + 1) := Submodule.subset_span ⟨d, g, h, rfl⟩
/-- Induction on the degree. -/
theorem hm_ind {P : ∀ n, (Es → A) → Prop} (zero : ∀ n, P n 0) (add : ∀ n f g, P n f → P n g → P n (f + g)) (smul : ∀ n (r : ℝ) f, P n f → P n (r • f)) (const : ∀ a, P 0 fun _ => a)
    (mul : ∀ n d g, g ∈ HM A n → P n g → P (n + 1) fun x => x d • g x) : ∀ n, ∀ f ∈ HM A n, P n f
  | 0, f, h => by
    induction h using Submodule.span_induction with
    | zero => exact zero 0
    | add a b _ _ ha hb => exact add 0 a b ha hb
    | smul r a _ ha => exact smul 0 r a ha
    | mem a ha => obtain ⟨a, rfl⟩ := ha; exact const a
  | n + 1, f, h => by
    induction h using Submodule.span_induction with
    | zero => exact zero _
    | add a b _ _ ha hb => exact add _ a b ha hb
    | smul r a _ ha => exact smul _ r a ha
    | mem a ha => obtain ⟨d, g, hg, rfl⟩ := ha; exact mul n d g hg (hm_ind zero add smul const mul n g hg)
theorem hm_lin {A' : Type*} [AddCommGroup A'] [Module ℝ A'] (L : A →ₗ[ℝ] A') {n : ℕ} {f : Es → A} (h : f ∈ HM A n) : (fun x => L (f x)) ∈ HM A' n := by
  refine hm_ind (P := fun n f => (fun x => L (f x)) ∈ HM A' n) (fun n => ?_) (fun n f g hf hg => ?_) (fun n r f hf => ?_) (fun a => hm_const _) (fun n d g _ hg => ?_) n f h
  · convert (HM A' n).zero_mem using 1; funext x; exact map_zero L
  · convert (HM A' n).add_mem hf hg using 1; funext x; exact map_add L _ _
  · convert (HM A' n).smul_mem r hf using 1; funext x; exact map_smul L _ _
  · convert hm_x d hg using 1; funext x; exact map_smul L _ _
theorem hm_sc {m n : ℕ} {f : Es → ℝ} {G : Es → A} (hf : f ∈ HM ℝ m) (hG : G ∈ HM A n) : (fun x => f x • G x) ∈ HM A (m + n) := by
  refine hm_ind (P := fun m f => (fun x => f x • G x) ∈ HM A (m + n)) (fun m => ?_) (fun m f g hf hg => ?_) (fun m r f hf => ?_) (fun a => ?_) (fun m d g _ hg => ?_) m f hf
  · convert (HM A (m + n)).zero_mem using 1; funext x; exact zero_smul ℝ _
  · convert (HM A (m + n)).add_mem hf hg using 1; funext x; exact add_smul _ _ _
  · convert (HM A (m + n)).smul_mem r hf using 1; funext x; exact mul_smul _ _ _
  · rw [Nat.zero_add]; exact (HM A n).smul_mem a hG
  · rw [show m + 1 + n = m + n + 1 by omega]; convert hm_x d hg using 1; funext x; exact mul_smul _ _ _
theorem hm_sum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → Es → A} (h : ∀ i ∈ s, F i ∈ HM A n) : (fun σ => ∑ i ∈ s, F i σ) ∈ HM A n := by
  convert (HM A n).sum_mem h using 1; funext σ; rw [Finset.sum_apply]
theorem hm_add {n : ℕ} {F G : Es → A} (h : F ∈ HM A n) (h' : G ∈ HM A n) : (fun σ => F σ + G σ) ∈ HM A n := (HM A n).add_mem h h'
theorem hm_sub {n : ℕ} {F G : Es → A} (h : F ∈ HM A n) (h' : G ∈ HM A n) : (fun σ => F σ - G σ) ∈ HM A n := (HM A n).sub_mem h h'
theorem hm_smul {n : ℕ} (r : ℝ) {F : Es → A} (h : F ∈ HM A n) : (fun σ => r • F σ) ∈ HM A n := (HM A n).smul_mem r h
end Poly

section Ring
variable {A : Type*} [Ring A] [Algebra ℝ A]
theorem hm_mul {m n : ℕ} {F G : Es → A} (hF : F ∈ HM A m) (hG : G ∈ HM A n) : (fun σ => F σ * G σ) ∈ HM A (m + n) := by
  refine hm_ind (P := fun m F => (fun x => F x * G x) ∈ HM A (m + n)) (fun m => ?_) (fun m f g hf hg => ?_) (fun m r f hf => ?_) (fun a => ?_) (fun m d g _ hg => ?_) m F hF
  · convert (HM A (m + n)).zero_mem using 1; funext x; exact zero_mul _
  · convert (HM A (m + n)).add_mem hf hg using 1; funext x; exact add_mul _ _ _
  · convert (HM A (m + n)).smul_mem r hf using 1; funext x; exact smul_mul_assoc _ _ _
  · rw [Nat.zero_add]; exact hm_lin (LinearMap.mulLeft ℝ a) hG
  · rw [show m + 1 + n = m + n + 1 by omega]; convert hm_x d hg using 1; funext x; exact smul_mul_assoc _ _ _
theorem hm_pow {n : ℕ} {F : Es → A} (h : F ∈ HM A n) : ∀ p : ℕ, (fun σ => F σ ^ p) ∈ HM A (n * p)
  | 0 => by simp only [pow_zero, mul_zero]; exact hm_const 1
  | p + 1 => by simp only [pow_succ]; exact hm_mul (hm_pow h p) h

abbrev tc (x : Es) : TrialCoordinates := trialCoordinates x
theorem hx_ (i : Fin 9) (a : Fin 3) : (fun x => tc x i a) ∈ HM ℝ 1 := by
  have h := hm_x (i, a) (hm_const (1 : ℝ))
  convert h using 1; funext x; exact (mul_one _).symm
attribute [local irreducible] HM
theorem x_one (i : Fin 9) (a : Fin 3) (g : A) : (fun σ => tc σ i a • g) ∈ HM A 1 := by
  have := hm_sc (n := 0) ((hx_ i a)) (hm_const g)
  rwa [Nat.add_zero] at this
theorem lin_mon (c : Fin 9 → Fin 3) (g : Fin 9 → A) : (fun σ => ∑ i, tc σ i (c i) • g i) ∈ HM A 1 := hm_sum univ (F := fun i σ => tc σ i (c i) • g i) fun i _ => x_one i (c i) (g i)
theorem z_mon (K : TrialColor → SpaceIndex → A) : (fun σ => coreZ K (tc σ)) ∈ HM A 1 := by
  unfold coreZ; exact hm_sum univ (F := fun a σ => ∑ i, tc σ i a • K a i) fun a _ => lin_mon (fun _ => a) (K a)
theorem y_mon (K : TrialColor → SpaceIndex → A) : (fun σ => coreY K (tc σ)) ∈ HM A 1 := by
  unfold coreY; exact hm_smul (1 / Real.sqrt 2) (z_mon K)
theorem entry_mon (K : TrialColor → SpaceIndex → A) (d c : Fin 3) : (fun σ => colorEntry K (tc σ) d c) ∈ HM A 1 := by
  unfold colorEntry; exact lin_mon (fun _ => d) (K c)
theorem s_mon : (fun σ => invariantS (tc σ)) ∈ HM ℝ 2 := by
  unfold invariantS
  exact hm_sum univ (F := fun i σ => ∑ a, tc σ i a ^ 2) fun i _ => hm_sum univ (F := fun a σ => tc σ i a ^ 2) fun a _ => hm_pow (n := 1) (hx_ i a) 2

open private colorSquare phiNumerator h3Contraction traceInsertion delta swapTensor colorSymmetricCube from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores
theorem b_mon (K : TrialColor → SpaceIndex → A) : (fun σ => colorSquare K (tc σ)) ∈ HM A 2 := by
  unfold colorSquare
  refine hm_sum univ (F := fun d σ => ∑ c ∈ Ioi d, (colorEntry K (tc σ) d c - colorEntry K (tc σ) c d) ^ 2) fun d _ => ?_
  exact hm_sum (Ioi d) (F := fun c σ => (colorEntry K (tc σ) d c - colorEntry K (tc σ) c d) ^ 2) fun c _ => hm_pow (n := 1) (hm_sub (entry_mon K d c) (entry_mon K c d)) 2
theorem phi_mon (K : TrialColor → SpaceIndex → A) : (fun σ => phiOperator K (tc σ)) ∈ HM A 3 := by
  have s : (fun σ => (160 * invariantS (tc σ)) • (1 : A)) ∈ HM A 2 := by
    have := hm_smul 160 (hm_sc (m := 2) (n := 0) ((s_mon)) (hm_const (1 : A)))
    have e : (fun σ => (160 * invariantS (tc σ)) • (1 : A)) = fun σ => (160 : ℝ) • invariantS (tc σ) • (1 : A) := funext fun σ => mul_smul _ _ _
    rw [e]; exact this
  unfold phiOperator phiNumerator
  exact hm_smul (1 / Real.sqrt 2) (hm_mul (m := 2) (n := 1) (hm_sub (hm_sub s (hm_pow (n := 1) (z_mon K) 2)) (b_mon K)) (z_mon K))

theorem cube_mon (a b c : Fin 3) (i j k : Fin 9) : (fun σ => colorSymmetricCube (tc σ) a b c (i, j, k)) ∈ HM ℝ 3 := by
  have t (a b c : Fin 3) : (fun σ => tc σ i a * tc σ j b * tc σ k c) ∈ HM ℝ 3 := hm_mul (m := 2) (n := 1) (hm_mul (m := 1) (n := 1) (hx_ i a) (hx_ j b)) (hx_ k c)
  exact hm_add (hm_add (hm_add (hm_add (hm_add (t a b c) (t a c b)) (t b a c)) (t b c a)) (t c a b)) (t c b a)
theorem sub_mon (a b c : Fin 3) (i j k : Fin 9) : (fun σ => ((5 : ℝ) • colorSymmetricCube (tc σ) - traceInsertion (colorSymmetricCube (tc σ))) a b c (i, j, k)) ∈ HM ℝ 3 := by
  have q (e : Fin 3) : (fun σ => ∑ d, colorSymmetricCube (tc σ) d d e (i, j, k)) ∈ HM ℝ 3 := hm_sum univ (F := fun d σ => colorSymmetricCube (tc σ) d d e (i, j, k)) fun d _ => cube_mon d d e i j k
  exact hm_sub (hm_smul 5 (cube_mon a b c i j k)) (hm_add (hm_add (hm_smul (delta a b) (q c)) (hm_smul (delta a c) (q b))) (hm_smul (delta b c) (q a)))
theorem tensor_mon (a b c : Fin 3) (i j k : Fin 9) : (fun σ => orderedH3Tensor (tc σ) a b c (i, j, k)) ∈ HM ℝ 3 := by
  have q (k : Fin 9) : (fun σ => ∑ l, ((5 : ℝ) • colorSymmetricCube (tc σ) - traceInsertion (colorSymmetricCube (tc σ))) a b c (l, l, k)) ∈ HM ℝ 3 :=
    hm_sum univ (F := fun l σ => ((5 : ℝ) • colorSymmetricCube (tc σ) - traceInsertion (colorSymmetricCube (tc σ))) a b c (l, l, k)) fun l _ => sub_mon a b c l l k
  exact hm_add (hm_add (hm_smul (delta i j) (q k)) (hm_smul (delta i k) (q j))) (hm_smul (delta j k) (q i))
theorem contraction_mon (K : TrialColor → SpaceIndex → A) {n : ℕ} {T : Es → Fin 3 → Fin 3 → Fin 3 → Fin 9 × Fin 9 × Fin 9 → ℝ} (h : ∀ a b c i j k, (fun σ => T σ a b c (i, j, k)) ∈ HM ℝ n) :
    (fun σ => h3Contraction K (T σ)) ∈ HM A n := by
  unfold h3Contraction
  refine hm_sum univ (F := fun a σ => ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun a _ => ?_
  refine hm_sum univ (F := fun b σ => ∑ c, ∑ i, ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun b _ => ?_
  refine hm_sum univ (F := fun c σ => ∑ i, ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun c _ => ?_
  refine hm_sum univ (F := fun i σ => ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun i _ => ?_
  refine hm_sum univ (F := fun j σ => ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun j _ => ?_
  exact hm_sum univ (F := fun k σ => T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun k _ => by
    have := hm_sc (n := 0) ((h a b c i j k)) (hm_const (K a i * K b j * K c k))
    rwa [Nat.add_zero] at this
theorem h3_mon (K : TrialColor → SpaceIndex → A) : (fun σ => h3Operator K (tc σ)) ∈ HM A 3 := by
  unfold h3Operator; exact hm_smul _ (contraction_mon K (T := fun σ => orderedH3Tensor (tc σ)) fun a b c i j k => tensor_mon a b c i j k)

/-- Every literal core. -/
theorem fam_hm (K : TrialColor → SpaceIndex → A) (f : Family) (p : ℕ) : (fun σ => familyOperator K f p (tc σ)) ∈ HM A (p + f.degree) := by
  have y := hm_pow (n := 1) (y_mon K) p
  rw [one_mul] at y
  cases f
  · exact hm_mul (n := 0) y (hm_const 1)
  · exact hm_mul (n := 3) y (phi_mon K)
  · exact hm_mul (n := 3) y (h3_mon K)
end Ring

/-! ### Derivatives -/
section Deriv
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem co_deriv (d e : Fin 9 × Fin 3) (x : Es) : HasFDerivAt (fun x : Es => x d) (EuclideanSpace.proj (𝕜 := ℝ) d : Es →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) d : Es →L[ℝ] ℝ).hasFDerivAt
/-- **The derivative in a direction.** -/
theorem hm_deriv (e : Fin 9 × Fin 3) {n : ℕ} {f : Es → V} (h : f ∈ HM V n) : Differentiable ℝ f ∧ ∃ g ∈ HM V (n - 1), (n = 0 → g = 0) ∧ ∀ x, fderiv ℝ f x (ed e) = g x := by
  refine hm_ind (P := fun n f => Differentiable ℝ f ∧ ∃ g ∈ HM V (n - 1), (n = 0 → g = 0) ∧ ∀ x, fderiv ℝ f x (ed e) = g x) (fun n => ?_) (fun n f g hf hg => ?_) (fun n r f hf => ?_) (fun a => ?_) (fun n d g hm hg => ?_) n f h
  · exact ⟨differentiable_const 0, 0, (HM V _).zero_mem, fun _ => rfl, fun x => by rw [show (0 : Es → V) = fun _ => 0 from rfl, fderiv_fun_const]; rfl⟩
  · obtain ⟨d1, g1, a1, b1, c1⟩ := hf; obtain ⟨d2, g2, a2, b2, c2⟩ := hg
    exact ⟨d1.add d2, g1 + g2, (HM V _).add_mem a1 a2, fun z => by rw [b1 z, b2 z, add_zero], fun x => by rw [fderiv_add (d1 x) (d2 x), _root_.add_apply, c1, c2]; rfl⟩
  · obtain ⟨d1, g1, a1, b1, c1⟩ := hf
    exact ⟨d1.const_smul r, r • g1, (HM V _).smul_mem r a1, fun z => by rw [b1 z, smul_zero], fun x => by rw [fderiv_const_smul (d1 x), _root_.smul_apply, c1]; rfl⟩
  · exact ⟨differentiable_const a, 0, (HM V _).zero_mem, fun _ => rfl, fun x => by rw [fderiv_fun_const]; rfl⟩
  · obtain ⟨d1, g1, a1, b1, c1⟩ := hg
    have k (x) := (co_deriv d e x).smul (d1 x).hasFDerivAt
    refine ⟨fun x => (k x).differentiableAt, fun x => (ed e : Es) d • g x + x d • g1 x, ?_, fun z => absurd z (Nat.succ_ne_zero n), fun x => ?_⟩
    · rw [Nat.add_sub_cancel]
      refine hm_add (hm_smul _ hm) ?_
      by_cases z : n = 0
      · subst z; rw [b1 rfl]; convert (HM V 0).zero_mem using 1; funext x; exact smul_zero _
      · have := hm_x d a1; rwa [show n - 1 + 1 = n by omega] at this
    · have q := congrArg (fun L : Es →L[ℝ] V => L (ed e)) (k x).fderiv
      refine q.trans ?_
      change x d • fderiv ℝ g x (ed e) + (ed e : Es) d • g x = _
      rw [c1, add_comm]
end Deriv

section Diag
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- **Diagonal points.** -/
theorem hm_diag {n : ℕ} {f : Es → V} (h : f ∈ HM V n) : (fun σ => f (Lp σ)) ∈ VMon V n := by
  refine hm_ind (P := fun n f => (fun σ => f (Lp σ)) ∈ VMon V n) (fun n => (VMon V n).zero_mem) (fun n f g hf hg => (VMon V n).add_mem hf hg) (fun n r f hf => (VMon V n).smul_mem r hf) (fun a => ?_) (fun n d g hm hg => ?_) n f h
  · exact Submodule.subset_span ⟨(0, 0, 0), a, rfl, funext fun σ => by simp [mn]⟩
  · obtain ⟨i, a⟩ := d
    by_cases c : i = sp a
    · have e : (fun σ : Fin 3 → ℝ => (Lp σ) (i, a) • g (Lp σ)) = fun σ => σ a • ContinuousLinearMap.id ℂ V (g (Lp σ)) := funext fun σ => by
        change lit σ (i, a) • _ = _; unfold lit; dsimp only; rw [ite_eq_left c]; rfl
      rw [e]; exact vmon_step (ContinuousLinearMap.id ℂ V) a hg
    · have e : (fun σ : Fin 3 → ℝ => (Lp σ) (i, a) • g (Lp σ)) = 0 := funext fun σ => by
        change lit σ (i, a) • _ = _; unfold lit; dsimp only; rw [ite_eq_right c, zero_smul]; rfl
      rw [e]; exact (VMon V _).zero_mem
end Diag

#print axioms fam_hm
#print axioms hm_deriv
#print axioms hm_diag
end
end FCP.HomPoly
