import InvariantPowers

/-! LOCAL CANDIDATE, not qualified. On diagonal points the literal cores are homogeneous polynomials.

`OMon A n`: functions of `σ` that are sums of `σ₀^i σ₁^j σ₂^k · a`, `i + j + k = n`, `a ∈ A`. The literal definitions of the field, `Φ`,
the ordered tensor and `H₃` are followed term by term, for any contractions (`family_mon`). -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.CoreShape
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.ReducedTrial FCP.DiagonalForm FCP.InvariantPowers

/-! ### Homogeneous polynomials with operator values -/
section Poly
variable {A : Type*} [Ring A] [Algebra ℝ A]
def OMon (A : Type*) [Ring A] [Algebra ℝ A] (n : ℕ) : Submodule ℝ ((Fin 3 → ℝ) → A) := Submodule.span ℝ {f | ∃ (t : ℕ × ℕ × ℕ) (a : A), t.1 + t.2.1 + t.2.2 = n ∧ f = fun σ => mn t σ • a}

theorem mn_mul (t t' : ℕ × ℕ × ℕ) (σ : Fin 3 → ℝ) : mn t σ * mn t' σ = mn (t.1 + t'.1, t.2.1 + t'.2.1, t.2.2 + t'.2.2) σ := by simp only [mn, pow_add]; ring
theorem omon_mul {m n : ℕ} {F G : (Fin 3 → ℝ) → A} (hF : F ∈ OMon A m) (hG : G ∈ OMon A n) : (fun σ => F σ * G σ) ∈ OMon A (m + n) := by
  induction hF using Submodule.span_induction with
  | zero => convert (OMon A (m + n)).zero_mem using 1; funext σ; exact zero_mul _
  | add a b _ _ ha hb => convert (OMon A (m + n)).add_mem ha hb using 1; funext σ; exact add_mul _ _ _
  | smul r a _ ha => convert (OMon A (m + n)).smul_mem r ha using 1; funext σ; exact smul_mul_assoc _ _ _
  | mem a ha =>
    obtain ⟨t, w, ht, rfl⟩ := ha
    induction hG using Submodule.span_induction with
    | zero => convert (OMon A (m + n)).zero_mem using 1; funext σ; exact mul_zero _
    | add a b _ _ ha hb => convert (OMon A (m + n)).add_mem ha hb using 1; funext σ; exact mul_add _ _ _
    | smul r a _ ha => convert (OMon A (m + n)).smul_mem r ha using 1; funext σ; exact mul_smul_comm _ _ _
    | mem b hb =>
      obtain ⟨t', w', ht', rfl⟩ := hb
      refine Submodule.subset_span ⟨(t.1 + t'.1, t.2.1 + t'.2.1, t.2.2 + t'.2.2), w * w', ?_, funext fun σ => ?_⟩
      · dsimp only; omega
      · dsimp only; rw [smul_mul_smul_comm, mn_mul]
theorem omon_sc {m n : ℕ} {f : (Fin 3 → ℝ) → ℝ} {G : (Fin 3 → ℝ) → A} (hf : f ∈ Mon m) (hG : G ∈ OMon A n) : (fun σ => f σ • G σ) ∈ OMon A (m + n) := by
  have : (fun σ => f σ • (1 : A)) ∈ OMon A m := by
    induction hf using Submodule.span_induction with
    | zero => convert (OMon A m).zero_mem using 1; funext σ; exact zero_smul _ _
    | add a b _ _ ha hb => convert (OMon A m).add_mem ha hb using 1; funext σ; exact add_smul _ _ _
    | smul r a _ ha => convert (OMon A m).smul_mem r ha using 1; funext σ; exact mul_smul _ _ _
    | mem a ha => obtain ⟨t, ht, rfl⟩ := ha; exact Submodule.subset_span ⟨t, 1, ht, rfl⟩
  convert omon_mul this hG using 1; funext σ; rw [smul_mul_assoc, one_mul]
theorem omon_const (a : A) : (fun _ => a) ∈ OMon A 0 := Submodule.subset_span ⟨(0, 0, 0), a, rfl, funext fun σ => by simp [mn]⟩
theorem omon_sum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → (Fin 3 → ℝ) → A} (h : ∀ i ∈ s, F i ∈ OMon A n) : (fun σ => ∑ i ∈ s, F i σ) ∈ OMon A n := by
  convert (OMon A n).sum_mem h using 1; funext σ; rw [Finset.sum_apply]
theorem omon_add {n : ℕ} {F G : (Fin 3 → ℝ) → A} (h : F ∈ OMon A n) (h' : G ∈ OMon A n) : (fun σ => F σ + G σ) ∈ OMon A n := (OMon A n).add_mem h h'
theorem omon_sub {n : ℕ} {F G : (Fin 3 → ℝ) → A} (h : F ∈ OMon A n) (h' : G ∈ OMon A n) : (fun σ => F σ - G σ) ∈ OMon A n := (OMon A n).sub_mem h h'
theorem omon_smul {n : ℕ} (r : ℝ) {F : (Fin 3 → ℝ) → A} (h : F ∈ OMon A n) : (fun σ => r • F σ) ∈ OMon A n := (OMon A n).smul_mem r h
theorem omon_pow {n : ℕ} {F : (Fin 3 → ℝ) → A} (h : F ∈ OMon A n) : ∀ p : ℕ, (fun σ => F σ ^ p) ∈ OMon A (n * p)
  | 0 => by simp only [pow_zero, mul_zero]; exact omon_const 1
  | p + 1 => by simp only [pow_succ]; exact omon_mul (omon_pow h p) h

/-- Scalars are the case `A = ℝ`. -/
theorem mon_iff {n : ℕ} {f : (Fin 3 → ℝ) → ℝ} (h : f ∈ OMon ℝ n) : f ∈ Mon n := by
  have : OMon ℝ n ≤ Mon n := Submodule.span_le.mpr (by
    rintro _ ⟨t, a, ht, rfl⟩
    have := (Mon n).smul_mem a (Submodule.subset_span ⟨t, ht, rfl⟩ : mn t ∈ Mon n)
    have e : (fun σ => mn t σ • a) = a • mn t := funext fun σ => mul_comm _ _
    rw [e]; exact this)
  exact this h

attribute [local irreducible] OMon Mon
variable {x : (Fin 3 → ℝ) → TrialCoordinates} (hx : ∀ i a, (fun σ => x σ i a) ∈ OMon ℝ 1)
include hx
theorem x_one (i : Fin 9) (a : Fin 3) (g : A) : (fun σ => x σ i a • g) ∈ OMon A 1 := by
  have := omon_sc (n := 0) (mon_iff (hx i a)) (omon_const g)
  rwa [Nat.add_zero] at this
theorem lin_mon (c : Fin 9 → Fin 3) (g : Fin 9 → A) : (fun σ => ∑ i, x σ i (c i) • g i) ∈ OMon A 1 := omon_sum univ (F := fun i σ => x σ i (c i) • g i) fun i _ => x_one hx i (c i) (g i)
theorem z_mon (K : TrialColor → SpaceIndex → A) : (fun σ => coreZ K (x σ)) ∈ OMon A 1 := by
  unfold coreZ; exact omon_sum univ (F := fun a σ => ∑ i, x σ i a • K a i) fun a _ => lin_mon hx (fun _ => a) (K a)
theorem y_mon (K : TrialColor → SpaceIndex → A) : (fun σ => coreY K (x σ)) ∈ OMon A 1 := by
  unfold coreY; exact omon_smul (1 / Real.sqrt 2) (z_mon hx K)
theorem entry_mon (K : TrialColor → SpaceIndex → A) (d c : Fin 3) : (fun σ => colorEntry K (x σ) d c) ∈ OMon A 1 := by
  unfold colorEntry; exact lin_mon hx (fun _ => d) (K c)
theorem s_mon : (fun σ => invariantS (x σ)) ∈ OMon ℝ 2 := by
  unfold invariantS
  exact omon_sum univ (F := fun i σ => ∑ a, x σ i a ^ 2) fun i _ => omon_sum univ (F := fun a σ => x σ i a ^ 2) fun a _ => omon_pow (n := 1) (hx i a) 2

open private colorSquare phiNumerator h3Contraction traceInsertion delta swapTensor colorSymmetricCube from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores
theorem b_mon (K : TrialColor → SpaceIndex → A) : (fun σ => colorSquare K (x σ)) ∈ OMon A 2 := by
  unfold colorSquare
  refine omon_sum univ (F := fun d σ => ∑ c ∈ Ioi d, (colorEntry K (x σ) d c - colorEntry K (x σ) c d) ^ 2) fun d _ => ?_
  exact omon_sum (Ioi d) (F := fun c σ => (colorEntry K (x σ) d c - colorEntry K (x σ) c d) ^ 2) fun c _ => omon_pow (n := 1) (omon_sub (entry_mon hx K d c) (entry_mon hx K c d)) 2
theorem phi_mon (K : TrialColor → SpaceIndex → A) : (fun σ => phiOperator K (x σ)) ∈ OMon A 3 := by
  have s : (fun σ => (160 * invariantS (x σ)) • (1 : A)) ∈ OMon A 2 := by
    have := omon_smul 160 (omon_sc (m := 2) (n := 0) (mon_iff (s_mon hx)) (omon_const (1 : A)))
    have e : (fun σ => (160 * invariantS (x σ)) • (1 : A)) = fun σ => (160 : ℝ) • invariantS (x σ) • (1 : A) := funext fun σ => mul_smul _ _ _
    rw [e]; exact this
  unfold phiOperator phiNumerator
  exact omon_smul (1 / Real.sqrt 2) (omon_mul (m := 2) (n := 1) (omon_sub (omon_sub s (omon_pow (n := 1) (z_mon hx K) 2)) (b_mon hx K)) (z_mon hx K))

theorem cube_mon (a b c : Fin 3) (i j k : Fin 9) : (fun σ => colorSymmetricCube (x σ) a b c (i, j, k)) ∈ OMon ℝ 3 := by
  have t (a b c : Fin 3) : (fun σ => x σ i a * x σ j b * x σ k c) ∈ OMon ℝ 3 := omon_mul (m := 2) (n := 1) (omon_mul (m := 1) (n := 1) (hx i a) (hx j b)) (hx k c)
  exact omon_add (omon_add (omon_add (omon_add (omon_add (t a b c) (t a c b)) (t b a c)) (t b c a)) (t c a b)) (t c b a)
theorem sub_mon (a b c : Fin 3) (i j k : Fin 9) : (fun σ => ((5 : ℝ) • colorSymmetricCube (x σ) - traceInsertion (colorSymmetricCube (x σ))) a b c (i, j, k)) ∈ OMon ℝ 3 := by
  have q (e : Fin 3) : (fun σ => ∑ d, colorSymmetricCube (x σ) d d e (i, j, k)) ∈ OMon ℝ 3 := omon_sum univ (F := fun d σ => colorSymmetricCube (x σ) d d e (i, j, k)) fun d _ => cube_mon hx d d e i j k
  exact omon_sub (omon_smul 5 (cube_mon hx a b c i j k)) (omon_add (omon_add (omon_smul (delta a b) (q c)) (omon_smul (delta a c) (q b))) (omon_smul (delta b c) (q a)))
theorem tensor_mon (a b c : Fin 3) (i j k : Fin 9) : (fun σ => orderedH3Tensor (x σ) a b c (i, j, k)) ∈ OMon ℝ 3 := by
  have q (k : Fin 9) : (fun σ => ∑ l, ((5 : ℝ) • colorSymmetricCube (x σ) - traceInsertion (colorSymmetricCube (x σ))) a b c (l, l, k)) ∈ OMon ℝ 3 :=
    omon_sum univ (F := fun l σ => ((5 : ℝ) • colorSymmetricCube (x σ) - traceInsertion (colorSymmetricCube (x σ))) a b c (l, l, k)) fun l _ => sub_mon hx a b c l l k
  exact omon_add (omon_add (omon_smul (delta i j) (q k)) (omon_smul (delta i k) (q j))) (omon_smul (delta j k) (q i))
theorem contraction_mon (K : TrialColor → SpaceIndex → A) {n : ℕ} {T : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 9 × Fin 9 × Fin 9 → ℝ} (h : ∀ a b c i j k, (fun σ => T σ a b c (i, j, k)) ∈ OMon ℝ n) :
    (fun σ => h3Contraction K (T σ)) ∈ OMon A n := by
  unfold h3Contraction
  refine omon_sum univ (F := fun a σ => ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun a _ => ?_
  refine omon_sum univ (F := fun b σ => ∑ c, ∑ i, ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun b _ => ?_
  refine omon_sum univ (F := fun c σ => ∑ i, ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun c _ => ?_
  refine omon_sum univ (F := fun i σ => ∑ j, ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun i _ => ?_
  refine omon_sum univ (F := fun j σ => ∑ k, T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun j _ => ?_
  exact omon_sum univ (F := fun k σ => T σ a b c (i, j, k) • (K a i * K b j * K c k)) fun k _ => by
    have := omon_sc (n := 0) (mon_iff (h a b c i j k)) (omon_const (K a i * K b j * K c k))
    rwa [Nat.add_zero] at this
theorem h3_mon (K : TrialColor → SpaceIndex → A) : (fun σ => h3Operator K (x σ)) ∈ OMon A 3 := by
  unfold h3Operator; exact omon_smul _ (contraction_mon hx K (T := fun σ => orderedH3Tensor (x σ)) fun a b c i j k => tensor_mon hx a b c i j k)

/-- Every literal core is homogeneous of degree `deg f + p`. -/
theorem family_mon (K : TrialColor → SpaceIndex → A) (f : Family) (p : ℕ) : (fun σ => familyOperator K f p (x σ)) ∈ OMon A (p + f.degree) := by
  have y := omon_pow (n := 1) (y_mon hx K) p
  rw [one_mul] at y
  cases f
  · exact omon_mul (n := 0) y (omon_const 1)
  · exact omon_mul (n := 3) y (phi_mon hx K)
  · exact omon_mul (n := 3) y (h3_mon hx K)
end Poly

/-- Evaluation on a vector. -/
theorem vmon_of {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {n : ℕ} {F : (Fin 3 → ℝ) → (V →L[ℝ] V)} (h : F ∈ OMon (V →L[ℝ] V) n) (v : V) : (fun σ => F σ v) ∈ VMon V n := by
  induction h using Submodule.span_induction with
  | zero => exact (VMon V n).zero_mem
  | add a b _ _ ha hb => exact (VMon V n).add_mem ha hb
  | smul r a _ ha => exact (VMon V n).smul_mem r ha
  | mem a ha => obtain ⟨t, a, ht, rfl⟩ := ha; exact Submodule.subset_span ⟨t, a v, ht, rfl⟩
theorem gen_mon {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (K : TrialColor → SpaceIndex → (V →L[ℝ] V)) (f : Family) (p : ℕ) (g : Family) (q : ℕ) (v : V) :
    (fun σ => rp (familyOperator K f p (fun i a => dg σ (i, a)) v) (familyOperator K g q (fun i a => dg σ (i, a)) v)) ∈ Mon ((p + f.degree) + (q + g.degree)) := by
  have hx : ∀ (i : Fin 9) (a : Fin 3), (fun σ : Fin 3 → ℝ => (fun i a => dg σ (i, a) : TrialCoordinates) i a) ∈ OMon ℝ 1 := fun i a => by
    by_cases h : i.val = a.val
    · refine Submodule.subset_span ?_
      fin_cases a
      · exact ⟨(1, 0, 0), 1, rfl, funext fun σ => by simp [dg, mn, h]⟩
      · exact ⟨(0, 1, 0), 1, rfl, funext fun σ => by simp [dg, mn, h]⟩
      · exact ⟨(0, 0, 1), 1, rfl, funext fun σ => by simp [dg, mn, h]⟩
    · have e : (fun σ : Fin 3 → ℝ => (fun i a => dg σ (i, a) : TrialCoordinates) i a) = 0 := funext fun σ => ite_eq_right h
      rw [e]; exact (OMon ℝ 1).zero_mem
  exact rp_mon (vmon_of (family_mon hx K f p) v) (vmon_of (family_mon hx K g q) v)

#print axioms family_mon
end
end FCP.CoreShape
