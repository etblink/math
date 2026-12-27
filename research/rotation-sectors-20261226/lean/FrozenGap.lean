import GaussianGap

/-! LOCAL CANDIDATE, not qualified. Mathlib only. Obligation D1 of `PROOF_OBLIGATION_ODD`, abstract form.

Occupation numbers: commuting symmetric idempotents `n j` on a Hilbert space `F`. `empty` is the product of `1 - n j`, the projection on the state with no mode occupied. Together with the oscillator: a function whose component `∫ g (empty f)` in the lowest level vanishes satisfies
`∫ |f|² ≤ Σ_j ∫ |n_j f|² + C/ω ∫ |∂f + ω x f|²`. -/
set_option autoImplicit false

namespace FCP.FrozenGap
noncomputable section
open MeasureTheory Real FCP.GaussianGap
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The product of `1 - n j` over a list. -/
def empty {k : ℕ} (n : Fin k → F →L[ℝ] F) (l : List (Fin k)) : F →L[ℝ] F := (l.map fun j => 1 - n j).prod

section Modes
variable {k : ℕ} {n : Fin k → F →L[ℝ] F} (hid : ∀ j y, n j (n j y) = n j y) (hsym : ∀ j x y, inner ℝ (n j x) y = inner ℝ x (n j y)) (hc : ∀ i j y, n i (n j y) = n j (n i y))
include hid hsym

/-- Pythagoras for one mode. -/
theorem split (j : Fin k) (y : F) : ‖(1 - n j) y‖ ^ 2 + ‖n j y‖ ^ 2 = ‖y‖ ^ 2 := by
  have h1 : inner ℝ ((1 - n j) y) (n j y) = 0 := by
    change inner ℝ (y - n j y) (n j y) = 0
    rw [inner_sub_left, hsym j y (n j y), hid, ← hsym, sub_self]
  have h2 : y = (1 - n j) y + n j y := by change y = (y - n j y) + n j y; abel
  conv_rhs => rw [h2, norm_add_sq_real, h1]
  ring

theorem empty_le (l : List (Fin k)) (y : F) : ‖empty n l y‖ ≤ ‖y‖ := by
  induction l with
  | nil => simp [empty]
  | cons j l ih =>
    have e : empty n (j :: l) y = (1 - n j) (empty n l y) := by simp [empty]
    rw [e]
    refine le_trans ?_ ih
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← split hid hsym j (empty n l y)]; linarith [sq_nonneg ‖n j (empty n l y)‖]

include hc in
/-- **Gap of the occupation numbers.** `|y|² - |empty y|² ≤ Σ |n_j y|²`. -/
theorem modes (l : List (Fin k)) (y : F) : ‖y‖ ^ 2 - ‖empty n l y‖ ^ 2 ≤ (l.map fun j => ‖n j y‖ ^ 2).sum := by
  induction l with
  | nil => simp [empty]
  | cons j l ih =>
    have e : empty n (j :: l) y = (1 - n j) (empty n l y) := by simp [empty]
    have hcomm : ∀ l : List (Fin k), n j (empty n l y) = empty n l (n j y) := fun l => by
      induction l with
      | nil => simp [empty]
      | cons i l ih2 =>
        have e1 : ∀ z, empty n (i :: l) z = empty n l z - n i (empty n l z) := fun z => by simp [empty]
        rw [e1, e1, _root_.map_sub, hc, ih2]
    have h1 := split hid hsym j (empty n l y)
    have h2 : ‖n j (empty n l y)‖ ^ 2 ≤ ‖n j y‖ ^ 2 := by rw [hcomm]; exact pow_le_pow_left₀ (norm_nonneg _) (empty_le hid hsym l _) 2
    rw [e, List.map_cons, List.sum_cons]; linarith

omit hsym in
include hc in
theorem kills (l : List (Fin k)) {j : Fin k} (hj : j ∈ l) (y : F) : n j (empty n l y) = 0 := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    have e1 : empty n (i :: l) y = empty n l y - n i (empty n l y) := by simp [empty]
    rw [e1, _root_.map_sub]
    rcases List.mem_cons.mp hj with h | h
    · rw [h, hid, sub_self]
    · rw [hc j i, ih h, _root_.map_zero, sub_zero]

omit hid hsym in
theorem fixed (l : List (Fin k)) {z : F} (h : ∀ j ∈ l, n j z = 0) : empty n l z = z := by
  induction l with
  | nil => simp [empty]
  | cons i l ih =>
    have e1 : empty n (i :: l) z = empty n l z - n i (empty n l z) := by simp [empty]
    rw [e1, ih fun j hj => h j (List.mem_cons_of_mem _ hj), h i List.mem_cons_self, sub_zero]

omit hid in
include hc in
theorem empty_symm (l : List (Fin k)) (x y : F) : inner ℝ (empty n l x) y = inner ℝ x (empty n l y) := by
  have hcomm : ∀ (j : Fin k) (l : List (Fin k)) (y : F), n j (empty n l y) = empty n l (n j y) := fun j l y => by
    induction l with
    | nil => simp [empty]
    | cons i l ih2 =>
      have e1 : ∀ z, empty n (i :: l) z = empty n l z - n i (empty n l z) := fun z => by simp [empty]
      rw [e1, e1, _root_.map_sub, hc, ih2]
  induction l generalizing x y with
  | nil => simp [empty]
  | cons i l ih =>
    have e1 : ∀ z, empty n (i :: l) z = empty n l z - n i (empty n l z) := fun z => by simp [empty]
    rw [e1, e1, inner_sub_left, inner_sub_right, ih, hsym, ih, hcomm]

include hc in
/-- **The projection on the lowest level commutes with everything that commutes with the number operator.** `B'` is the adjoint of `B`. -/
theorem empty_comm (l : List (Fin k)) {B B' : F →L[ℝ] F} (hB : ∀ x y, inner ℝ (B x) y = inner ℝ x (B' y)) (h : ∀ y, B (l.map fun j => n j y).sum = (l.map fun j => n j (B y)).sum) (h' : ∀ y, B' (l.map fun j => n j y).sum = (l.map fun j => n j (B' y)).sum) (y : F) :
    B (empty n l y) = empty n l (B y) := by
  -- the lowest level is the kernel of the number operator
  have ker : ∀ z, (l.map fun j => n j z).sum = 0 → empty n l z = z := fun z hz => by
    have h1 : ∀ l : List (Fin k), inner ℝ (l.map fun j => n j z).sum z = (l.map fun j => ‖n j z‖ ^ 2).sum := fun l => by
      induction l with
      | nil => simp
      | cons i l ih => rw [List.map_cons, List.sum_cons, inner_add_left, ih, List.map_cons, List.sum_cons, ← hid i z, hsym i, hid, real_inner_self_eq_norm_sq]
    have h2 : (l.map fun j => ‖n j z‖ ^ 2).sum = 0 := by rw [← h1, hz, inner_zero_left]
    refine fixed l fun j hj => ?_
    have h3 : ‖n j z‖ ^ 2 ≤ 0 := by
      rw [← h2]
      exact List.single_le_sum (fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; exact sq_nonneg _) _ (List.mem_map_of_mem (f := fun j => ‖n j z‖ ^ 2) hj)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _)))
  have stays : ∀ {B : F →L[ℝ] F}, (∀ y, B (l.map fun j => n j y).sum = (l.map fun j => n j (B y)).sum) → ∀ y, empty n l (B (empty n l y)) = B (empty n l y) := fun {B} hb y => by
    refine ker _ ?_
    rw [← hb]
    have : (l.map fun j => n j (empty n l y)).sum = 0 := List.sum_eq_zero fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact kills hid hc l hi y
    rw [this, _root_.map_zero]
  rw [← stays h y]
  refine ext_inner_right ℝ fun x => ?_
  rw [empty_symm hsym hc, hB, empty_symm hsym hc, stays h' x, ← hB, ← empty_symm hsym hc]
end Modes

section Together
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]

/-- The constant of the oscillator gap. -/
def C (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : ℝ := π ^ 2 / 8 * 2 ^ (Module.finrank ℝ E / 2 : ℝ)

/-- **Frozen gap.** -/
theorem frozen_gap {k : ℕ} {n : Fin k → F →L[ℝ] F} (hid : ∀ j y, n j (n j y) = n j y) (hsym : ∀ j x y, inner ℝ (n j x) y = inner ℝ x (n j y)) (hc : ∀ i j y, n i (n j y) = n j (n i y)) (l : List (Fin k))
    {f : E → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {ω : ℝ} (hω : 0 < ω) :
    (∫ x, ‖f x‖ ^ 2) - ‖empty n l (∫ x, g ω x • f x)‖ ^ 2 / Z E ω ≤ (l.map fun j => ∫ x, ‖n j (f x)‖ ^ 2).sum + C E / ω * ∫ x, ‖lower ω f x‖ ^ 2 := by
  let P := empty n l
  have hPf : ContDiff ℝ 1 fun x => P (f x) := P.contDiff.comp hf
  have hPs : HasCompactSupport fun x => P (f x) := hs.comp_left (map_zero P)
  have sqi : ∀ T : F →L[ℝ] F, Integrable fun x => ‖T (f x)‖ ^ 2 := fun T => by
    have h1 : HasCompactSupport fun x => ‖T (f x)‖ ^ 2 := hs.comp_left (g := fun v : F => ‖T v‖ ^ 2) (by simp)
    exact ((T.continuous.comp hf.continuous).norm.pow 2).integrable_of_hasCompactSupport h1
  have hfi : Integrable fun x => ‖f x‖ ^ 2 := sqi 1
  -- fermions, at every point
  have a1 : (∫ x, ‖f x‖ ^ 2) - ∫ x, ‖P (f x)‖ ^ 2 ≤ (l.map fun j => ∫ x, ‖n j (f x)‖ ^ 2).sum := by
    have hsum : ∀ l : List (Fin k), Integrable (fun x => (l.map fun j => ‖n j (f x)‖ ^ 2).sum) ∧ ∫ x, (l.map fun j => ‖n j (f x)‖ ^ 2).sum = (l.map fun j => ∫ x, ‖n j (f x)‖ ^ 2).sum := fun l => by
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ⟨(sqi (n j)).add ih.1, by rw [integral_add (sqi (n j)) ih.1, ih.2]⟩
    rw [← integral_sub hfi (sqi P), ← (hsum l).2]
    exact integral_mono (hfi.sub (sqi P)) (hsum l).1 fun x => modes hid hsym hc l (f x)
  -- oscillator, for `P f`
  have a2 := gap hPf hPs hω
  have e1 : ∫ x, g ω x • P (f x) = P (∫ x, g ω x • f x) := by
    have hi : Integrable fun x => g ω x • f x := ((by unfold g; fun_prop : Continuous (g ω : E → ℝ)).smul hf.continuous).integrable_of_hasCompactSupport hs.smul_left
    rw [← P.integral_comp_comm hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (P.map_smul _ _).symm)
  have e2 : ∀ x, ‖lower ω (fun x => P (f x)) x‖ ≤ ‖lower ω f x‖ := fun x => by
    have h1 : lower ω (fun x => P (f x)) x = P.comp (lower ω f x) := by
      have h2 : fderiv ℝ (fun x => P (f x)) x = P.comp (fderiv ℝ f x) := (P.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
      unfold lower; rw [h2]; ext v; simp
    rw [h1]
    refine (P.opNorm_comp_le _).trans ?_
    have h3 : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by rw [one_mul]; exact empty_le hid hsym l y
    exact mul_le_of_le_one_left (norm_nonneg _) h3
  have a3 : ∫ x, ‖lower ω (fun x => P (f x)) x‖ ^ 2 ≤ ∫ x, ‖lower ω f x‖ ^ 2 :=
    integral_mono (lower_integrable hPf hPs ω) (lower_integrable hf hs ω) fun x => pow_le_pow_left₀ (norm_nonneg _) (e2 x) 2
  rw [e1] at a2
  have a4 : π ^ 2 / 8 * (2 ^ (Module.finrank ℝ E / 2 : ℝ) / ω) = C E / ω := by unfold C; ring
  rw [a4] at a2
  have a5 : C E / ω * ∫ x, ‖lower ω (fun x => P (f x)) x‖ ^ 2 ≤ C E / ω * ∫ x, ‖lower ω f x‖ ^ 2 := mul_le_mul_of_nonneg_left a3 (by unfold C; positivity)
  change (∫ x, ‖f x‖ ^ 2) - ‖P (∫ x, g ω x • f x)‖ ^ 2 / Z E ω ≤ _
  linarith

/-- A function without component in the lowest level. -/
theorem no_lowest {k : ℕ} {n : Fin k → F →L[ℝ] F} (hid : ∀ j y, n j (n j y) = n j y) (hsym : ∀ j x y, inner ℝ (n j x) y = inner ℝ x (n j y)) (hc : ∀ i j y, n i (n j y) = n j (n i y)) (l : List (Fin k))
    {f : E → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {ω : ℝ} (hω : 0 < ω) (h0 : empty n l (∫ x, g ω x • f x) = 0) :
    ∫ x, ‖f x‖ ^ 2 ≤ (l.map fun j => ∫ x, ‖n j (f x)‖ ^ 2).sum + C E / ω * ∫ x, ‖lower ω f x‖ ^ 2 := by
  have h := frozen_gap hid hsym hc l hf hs hω
  rw [h0, norm_zero] at h; simpa using h
end Together

#print axioms modes
#print axioms kills
#print axioms empty_comm
#print axioms frozen_gap
#print axioms no_lowest
end
end FCP.FrozenGap
