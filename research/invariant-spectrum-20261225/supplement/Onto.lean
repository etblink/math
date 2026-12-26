import QuarterTurn
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

/-! SUPPLEMENT, Mathlib only. A subgroup of the orthogonal group that contains all rotations in the planes `(i, o)`, `o` one fixed axis, contains every orthogonal matrix of determinant one. Reflections generate the orthogonal group (Mathlib); an even product of them is reached. -/
set_option autoImplicit false

namespace FCP.Onto
noncomputable section
open NormedSpace FCP.QuarterTurn

section Abstract
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem reflection_conj (h : F ≃ₗᵢ[ℝ] F) (v : F) : (ℝ ∙ h v)ᗮ.reflection = h * (ℝ ∙ v)ᗮ.reflection * h⁻¹ := by
  apply LinearIsometryEquiv.ext
  intro x
  change _ = h ((ℝ ∙ v)ᗮ.reflection (h.symm x))
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, Submodule.reflection_singleton_apply]
  have h1 : inner ℝ (h v) x = inner ℝ v (h.symm x) := by
    conv_lhs => rw [← h.apply_symm_apply x]
    exact h.inner_map_map _ _
  rw [h1, h.norm_map]
  simp

/-- `Γ` acts transitively on unit vectors and is normalised by the reflection `ρ` along `e`. Then `Γ ∪ ρΓ` is everything. -/
theorem all_of_transitive (Γ : Subgroup (F ≃ₗᵢ[ℝ] F)) (e : F) (hT : ∀ v : F, ‖v‖ = 1 → ∃ h ∈ Γ, h e = v)
    (hN : ∀ h ∈ Γ, (ℝ ∙ e)ᗮ.reflection * h * (ℝ ∙ e)ᗮ.reflection ∈ Γ) (φ : F ≃ₗᵢ[ℝ] F) : φ ∈ Γ ∨ (ℝ ∙ e)ᗮ.reflection * φ ∈ Γ := by
  set ρ := (ℝ ∙ e)ᗮ.reflection with hρ
  have hρ2 : ρ * ρ = 1 := Submodule.reflection_mul_reflection _
  have hρi : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_left hρ2
  let N : Subgroup (F ≃ₗᵢ[ℝ] F) :=
    { carrier := {φ | φ ∈ Γ ∨ ρ * φ ∈ Γ}
      one_mem' := Or.inl Γ.one_mem
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl (Γ.mul_mem ha hb)
        · refine Or.inr ?_
          have := Γ.mul_mem (hN a ha) hb
          rwa [show ρ * a * ρ * (ρ * b) = ρ * (a * b) by rw [mul_assoc (ρ * a), ← mul_assoc ρ ρ, hρ2, one_mul, mul_assoc]] at this
        · refine Or.inr ?_
          have := Γ.mul_mem ha hb
          rwa [mul_assoc] at this
        · refine Or.inl ?_
          have := Γ.mul_mem (hN _ ha) hb
          rwa [show ρ * (ρ * a) * ρ * (ρ * b) = a * b by rw [← mul_assoc ρ ρ, hρ2, one_mul, mul_assoc a, ← mul_assoc ρ ρ, hρ2, one_mul]] at this
      inv_mem' := by
        rintro a (ha | ha)
        · exact Or.inl (Γ.inv_mem ha)
        · refine Or.inr ?_
          have := hN _ (Γ.inv_mem ha)
          rwa [mul_inv_rev, hρi, mul_assoc, mul_assoc, hρ2, mul_one] at this }
  have hall : N = ⊤ := by
    rw [← top_le_iff, ← LinearIsometryEquiv.reflections_generate, Subgroup.closure_le]
    rintro _ ⟨v, rfl⟩
    by_cases hv : v = 0
    · refine Or.inl ?_
      have : (ℝ ∙ v)ᗮ.reflection = 1 := by
        apply LinearIsometryEquiv.ext
        intro x
        subst hv
        change _ = x
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]; simp
      change (ℝ ∙ v)ᗮ.reflection ∈ Γ
      rw [this]; exact Γ.one_mem
    · obtain ⟨h, hh, he⟩ := hT (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
      have hs : (ℝ ∙ v) = (ℝ ∙ h e) := by
        rw [he]
        exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v).symm
      refine Or.inr ?_
      change ρ * (ℝ ∙ v)ᗮ.reflection ∈ Γ
      have hr : (ℝ ∙ v)ᗮ.reflection = (ℝ ∙ h e)ᗮ.reflection := by congr 2
      rw [show (ℝ ∙ v)ᗮ.reflection = h * ρ * h⁻¹ by rw [hr, reflection_conj]]
      rw [show ρ * (h * ρ * h⁻¹) = ρ * h * ρ * h⁻¹ by simp only [mul_assoc]]
      exact Γ.mul_mem (hN h hh) (Γ.inv_mem hh)
  have h : φ ∈ N := by rw [hall]; exact Subgroup.mem_top φ
  exact h
end Abstract

section Matrices
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rotation in the plane `(i, o)`, in closed form. -/
theorem exp_G {i o : n} (hi : i ≠ o) (t : ℝ) : exp (t • G i o) = (1 - (Matrix.single i i 1 + Matrix.single o o 1)) + Real.cos t • (Matrix.single i i 1 + Matrix.single o o 1) + Real.sin t • G i o := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  set P : Matrix n n ℝ := Matrix.single i i 1 + Matrix.single o o 1 with hP
  have hGP : G i o * P = G i o := by simp [G, hP, sub_mul, mul_add, hi, Ne.symm hi]; try abel
  have hGG : G i o * G i o = -P := by simp [G, hP, sub_mul, mul_sub, hi, Ne.symm hi]; try abel
  let W : ℝ → Matrix n n ℝ := fun s => exp (s • -(G i o)) * ((1 - P) + Real.cos s • P + Real.sin s • G i o)
  have hd : ∀ s, HasDerivAt W 0 s := fun s => by
    have a1 := hasDerivAt_exp_smul_const (-(G i o)) s
    have a2 : HasDerivAt (fun s : ℝ => (1 - P) + Real.cos s • P + Real.sin s • G i o) (-Real.sin s • P + Real.cos s • G i o) s :=
      (((Real.hasDerivAt_cos s).smul_const P).const_add (1 - P)).add ((Real.hasDerivAt_sin s).smul_const (G i o))
    refine (a1.mul a2).congr_deriv ?_
    have e : G i o * ((1 - P) + Real.cos s • P + Real.sin s • G i o) = -Real.sin s • P + Real.cos s • G i o := by
      simp only [mul_add, mul_sub, mul_one, mul_smul_comm, hGP, hGG, sub_self, zero_add, smul_neg, neg_smul]; abel
    have g : ∀ a V V' : Matrix n n ℝ, G i o * V = V' → a * -(G i o) * V + a * V' = 0 := fun a V V' h => by
      rw [mul_assoc, neg_mul, h, mul_neg, neg_add_cancel]
    exact g _ _ _ e
  have hc : W t = W 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h0 : W 0 = 1 := by simp [W]
  have hinv : exp (t • G i o) * exp (t • -(G i o)) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl (t • G i o)).neg_right, add_neg_cancel, exp_zero]
  calc _ = exp (t • G i o) * W t := by rw [hc, h0, mul_one]
    _ = _ := by simp only [W]; rw [← mul_assoc, hinv, one_mul]

/-- Orthogonal matrices as isometries. -/
def iso : unitary (Matrix n n ℝ) →* (EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp (Unitary.map
    { toFun := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ), map_one' := map_one _, map_mul' := map_mul _, map_star' := map_star _ }).toMonoidHom

theorem iso_apply (A : unitary (Matrix n n ℝ)) (v : EuclideanSpace ℝ n) (k : n) : iso A v k = ∑ l, (A : Matrix n n ℝ) k l * v l := rfl

theorem iso_injective : Function.Injective (iso (n := n)) := fun A B h => by
  apply Subtype.ext
  ext k l
  have := congrArg (fun φ : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n => φ (EuclideanSpace.single l 1) k) h
  simpa [iso_apply] using this

/-- The matrix `diag(1,…,1,-1)`, minus one at `o`. -/
def flip (o : n) : Matrix n n ℝ := 1 - (2 : ℝ) • Matrix.single o o 1

theorem flip_G {i o : n} (hi : i ≠ o) : flip o * G i o * flip o = -G i o := by
  have h1 : Matrix.single o o (1 : ℝ) * G i o = -Matrix.single o i 1 := by simp [G, mul_sub, Ne.symm hi]
  have h2 : G i o * Matrix.single o o (1 : ℝ) = Matrix.single i o 1 := by simp [G, sub_mul, hi]
  have h3 : Matrix.single o i (1 : ℝ) * Matrix.single o o 1 = 0 := by simp [hi]
  simp only [flip, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1, h2, neg_mul, h3]
  unfold G; module

theorem single_sq (o : n) : Matrix.single o o (1 : ℝ) * Matrix.single o o 1 = Matrix.single o o 1 := by simp

theorem flip_sq (o : n) : flip o * flip o = (1 : Matrix n n ℝ) := by
  simp only [flip, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, single_sq]; module

theorem flip_det (o : n) : (flip o).det = -1 := by
  have : flip o = Matrix.diagonal fun i : n => if i = o then (-1 : ℝ) else 1 := by
    ext i j
    simp only [flip, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; by_cases h2 : i = o
      · subst h2; norm_num
      · simp [h2, Ne.symm h2]
    · have : ¬ (o = i ∧ o = j) := fun h3 => h (h3.1.symm.trans h3.2)
      simp [h, this]
  rw [this, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ o]; simp

theorem flip_exp {i o : n} (hi : i ≠ o) (t : ℝ) : flip o * exp (t • G i o) * flip o = exp ((-t) • G i o) := by
  rw [exp_G hi, exp_G hi, Real.cos_neg, Real.sin_neg]
  have h1 : flip o * (Matrix.single i i 1 + Matrix.single o o 1) * flip o = (Matrix.single i i 1 + Matrix.single o o 1 : Matrix n n ℝ) := by
    have h1 : Matrix.single o o (1 : ℝ) * Matrix.single i i 1 = 0 := by simp [Ne.symm hi]
    have h2 : Matrix.single i i (1 : ℝ) * Matrix.single o o 1 = 0 := by simp [hi]
    simp only [flip, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, single_sq, h1, h2, zero_mul]; module
  set P : Matrix n n ℝ := Matrix.single i i 1 + Matrix.single o o 1
  calc _ = (flip o * flip o - flip o * P * flip o) + Real.cos t • (flip o * P * flip o) + Real.sin t • (flip o * G i o * flip o) := by
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    _ = _ := by rw [flip_sq, h1, flip_G hi]; module

/-- The generators: rotations in the planes `(i, o)`. -/
def planeSet (o : n) : Set (unitary (Matrix n n ℝ)) := {g | ∃ i, i ≠ o ∧ ∃ t : ℝ, (g : Matrix n n ℝ) = exp (t • G i o)}

theorem G_unitary (i j : n) (t : ℝ) : exp (t • G i j) ∈ unitary (Matrix n n ℝ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial]
  simp only [G, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_single, star_one]; module

/-- One generator. -/
def gen (i j : n) (t : ℝ) : unitary (Matrix n n ℝ) := ⟨exp (t • G i j), G_unitary i j t⟩

def flipU (o : n) : unitary (Matrix n n ℝ) := ⟨flip o, by
  have h : star (flip o) = flip o := by simp [flip, Matrix.star_eq_conjTranspose]
  rw [Unitary.mem_iff, h]; exact ⟨flip_sq o, flip_sq o⟩⟩

theorem flipU_sq (o : n) : flipU o * flipU o = 1 := Subtype.ext (flip_sq o)

theorem flipU_conj (o : n) {h : unitary (Matrix n n ℝ)} (hh : h ∈ Subgroup.closure (planeSet o)) : flipU o * h * flipU o ∈ Subgroup.closure (planeSet o) := by
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, t, ht⟩ := hg
    refine Subgroup.subset_closure ⟨i, hi, -t, ?_⟩
    change flip o * (g : Matrix n n ℝ) * flip o = _
    rw [ht, flip_exp hi]
  | one => rw [mul_one, flipU_sq]; exact Subgroup.one_mem _
  | mul a b _ _ ha hb =>
    have := Subgroup.mul_mem _ ha hb
    rwa [show flipU o * a * flipU o * (flipU o * b * flipU o) = flipU o * (a * b) * flipU o by
      calc _ = flipU o * a * (flipU o * flipU o) * b * flipU o := by simp only [mul_assoc]
        _ = _ := by rw [flipU_sq, mul_one]; simp only [mul_assoc]] at this
  | inv a _ ha =>
    have hi : (flipU o)⁻¹ = flipU o := inv_eq_of_mul_eq_one_left (flipU_sq o)
    have := Subgroup.inv_mem _ ha
    rwa [mul_inv_rev, mul_inv_rev, hi, ← mul_assoc] at this

theorem det_one (o : n) {h : unitary (Matrix n n ℝ)} (hh : h ∈ Subgroup.closure (planeSet o)) : (h : Matrix n n ℝ).det = 1 := by
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, -, t, ht⟩ := hg
    let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
    have h1 : (g : Matrix n n ℝ) = (gen i o (t / 2) : Matrix n n ℝ) * (gen i o (t / 2) : Matrix n n ℝ) := by
      rw [ht]; change _ = exp _ * exp _
      rw [← exp_add_of_commute (Commute.refl _), ← add_smul, add_halves]
    have h2 : (gen i o (t / 2) : Matrix n n ℝ).det * (gen i o (t / 2) : Matrix n n ℝ).det = 1 := by
      have := congrArg Matrix.det (Unitary.star_mul_self_of_mem (gen i o (t / 2)).2)
      rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at this
    rw [h1, Matrix.det_mul, h2]
  | one => exact Matrix.det_one
  | mul a b _ _ ha hb => change ((a : Matrix n n ℝ) * (b : Matrix n n ℝ)).det = 1; rw [Matrix.det_mul, ha, hb, one_mul]
  | inv a _ ha =>
    change (star (a : Matrix n n ℝ)).det = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, ha, star_trivial]

theorem iso_flip (o : n) : iso (flipU o) = (ℝ ∙ (EuclideanSpace.single o (1 : ℝ)))ᗮ.reflection := by
  apply LinearIsometryEquiv.ext
  intro x
  ext k
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, iso_apply]
  change ∑ l, flip o k l * x l = _
  simp only [flip, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  by_cases h : k = o
  · subst h; simp [EuclideanSpace.inner_single_left]; try ring
  · simp [EuclideanSpace.inner_single_left, h, Ne.symm h]

/-- How a generator moves a vector. -/
theorem iso_gen {i o : n} (hi : i ≠ o) (t : ℝ) (v : EuclideanSpace ℝ n) (k : n) :
    iso (gen i o t) v k = if k = i then Real.cos t * v i + Real.sin t * v o else if k = o then Real.cos t * v o - Real.sin t * v i else v k := by
  rw [iso_apply]
  change ∑ l, exp (t • G i o) k l * v l = _
  rw [exp_G hi]
  unfold G
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply, smul_eq_mul]
  have key : ∀ (a b : n), ∑ l, (if a = k ∧ b = l then (1 : ℝ) else 0) * v l = if a = k then v b else 0 := fun a b => by
    by_cases ha : a = k <;> simp [ha]
  have h2 : ∑ l, (if k = l then (1 : ℝ) else 0) * v l = v k := by simp
  calc _ = ∑ l, ((if k = l then (1 : ℝ) else 0) * v l) + (Real.cos t - 1) * (∑ l, (if i = k ∧ i = l then (1 : ℝ) else 0) * v l + ∑ l, (if o = k ∧ o = l then (1 : ℝ) else 0) * v l) + Real.sin t * (∑ l, (if i = k ∧ o = l then (1 : ℝ) else 0) * v l - ∑ l, (if o = k ∧ i = l then (1 : ℝ) else 0) * v l) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [h2, key, key, key, key]
        by_cases h3 : k = i
        · subst h3; simp [Ne.symm hi]; ring
        · by_cases h4 : k = o
          · subst h4; simp [hi, h3]; ring
          · simp [h3, h4, Ne.symm h3, Ne.symm h4]

theorem exists_angle (a b : ℝ) : ∃ t, Real.cos t * a + Real.sin t * b = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨0, by rw [h.1, h.2]; ring⟩
  · let z : ℂ := ⟨b, -a⟩
    have hz : z ≠ 0 := fun e => h ⟨by have := congrArg Complex.im e; simpa [z] using this, by have := congrArg Complex.re e; simpa [z] using this⟩
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine ⟨Complex.arg z, ?_⟩
    rw [Complex.cos_arg hz, Complex.sin_arg]
    change b / ‖z‖ * a + -a / ‖z‖ * b = 0
    ring

theorem transitive (o : n) (hn : ∃ i, i ≠ o) (s : Finset n) : ∀ v : EuclideanSpace ℝ n, ‖v‖ = 1 → (∀ i, i ∉ s → i ≠ o → v i = 0) → ∃ h ∈ Subgroup.closure (planeSet o), iso h (EuclideanSpace.single o (1 : ℝ)) = v := by
  induction s using Finset.induction_on with
  | empty =>
    intro v h1 h0
    have hv : v = EuclideanSpace.single o (v o) := by
      ext i; by_cases hi : i = o
      · subst hi; simp
      · simp [hi, h0 i (Finset.notMem_empty _) hi]
    have h2 : |v o| = 1 := by rw [hv] at h1; simpa using h1
    rcases eq_or_eq_neg_of_abs_eq h2 with h | h
    · exact ⟨1, Subgroup.one_mem _, by rw [map_one, hv, h]; rfl⟩
    · obtain ⟨i, hi⟩ := hn
      refine ⟨gen i o Real.pi, Subgroup.subset_closure ⟨i, hi, Real.pi, rfl⟩, ?_⟩
      rw [hv, h]
      ext k
      rw [iso_gen hi]
      by_cases h3 : k = i
      · subst h3; simp [hi]
      · by_cases h4 : k = o
        · subst h4; simp [hi, Ne.symm hi]
        · simp [h3, h4]
  | insert a s ha ih =>
    intro v h1 h0
    by_cases hao : a = o
    · exact ih v h1 fun i hi hio => h0 i (by rw [Finset.mem_insert, not_or]; exact ⟨fun e => hio (e.trans hao), hi⟩) hio
    · obtain ⟨t, ht⟩ := exists_angle (v a) (v o)
      obtain ⟨h, hh, he⟩ := ih (iso (gen a o t) v) (by rw [LinearIsometryEquiv.norm_map, h1]) fun i hi hio => by
        rw [iso_gen hao]
        by_cases hia : i = a
        · rw [ite_eq_left hia, ht]
        · rw [ite_eq_right hia, ite_eq_right hio]
          exact h0 i (by rw [Finset.mem_insert, not_or]; exact ⟨hia, hi⟩) hio
      refine ⟨(gen a o t)⁻¹ * h, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, hao, t, rfl⟩)) hh, ?_⟩
      rw [map_mul, map_inv]
      change (iso (gen a o t)).symm (iso h _) = v
      rw [he, LinearIsometryEquiv.symm_apply_apply]

/-- **Onto.** The rotations in the planes `(i, o)` generate every orthogonal matrix of determinant one, without taking a closure. -/
theorem generate (o : n) (hn : ∃ i, i ≠ o) (R : unitary (Matrix n n ℝ)) (hR : (R : Matrix n n ℝ).det = 1) : R ∈ Subgroup.closure (planeSet o) := by
  have h := all_of_transitive ((Subgroup.closure (planeSet o)).map iso) (EuclideanSpace.single o (1 : ℝ))
    (fun v hv => by
      obtain ⟨h, hh, he⟩ := transitive o hn Finset.univ v hv fun i hi => absurd (Finset.mem_univ i) hi
      exact ⟨iso h, Subgroup.mem_map_of_mem _ hh, he⟩)
    (fun φ hφ => by
      obtain ⟨h, hh, rfl⟩ := hφ
      rw [← iso_flip, ← map_mul, ← map_mul]
      exact Subgroup.mem_map_of_mem _ (flipU_conj o hh)) (iso R)
  rcases h with ⟨h, hh, he⟩ | ⟨h, hh, he⟩
  · rwa [← iso_injective he]
  · rw [← iso_flip, ← map_mul] at he
    have h1 := det_one o hh
    rw [iso_injective he] at h1
    change (flip o * (R : Matrix n n ℝ)).det = 1 at h1
    rw [Matrix.det_mul, hR, flip_det] at h1
    norm_num at h1
end Matrices

#print axioms all_of_transitive
#print axioms exp_G
#print axioms iso_injective
#print axioms flipU_conj
#print axioms det_one
#print axioms iso_flip
#print axioms iso_gen
#print axioms transitive
#print axioms generate
end
end FCP.Onto
