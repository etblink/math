import FibreGap
import LevelSymmetry
import SliceField

/-! LOCAL CANDIDATE, not qualified. Obligation D1b of `PROOF_OBLIGATION_ODD`: the gap for the original frozen energy.

Slice `x_{·c} = r e_8`, `ω = √2 r`. If for every value of the two coordinates along the frozen direction the component of `f` in the lowest level vanishes, then `√2 r ∫ |f|² ≤ 2 C · frozenEnergy f`, with a constant `C` that does not depend on `f`, `r`, `c`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.SliceGap
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.GaussianGap FCP.FrozenGap FCP.FibreGap FCP.HeavyModes FCP.LowestLevel FCP.LevelSymmetry FCP.FrozenSource FCP.FrozenInequality FCP.SliceBound FCP.SliceField
open FCP.CoreRotation (coord momentum majorana core_relations)

/-! ### The heavy fermions of the frozen field, at an abstract carrier. -/
section Field
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
attribute [local instance] InnerProductSpace.complexToReal

/-- The sign of the coupling, `κ = 1` for `c = 1` and `-1` otherwise. -/
def sgn (c : Fin 3) : ℤ := if c = 1 then 1 else -1

theorem sgn_sq (c : Fin 3) : sgn c * sgn c = 1 := by revert c; decide

theorem ne01 (c : Fin 3) : c.succAbove (0 : Fin 2) ≠ c.succAbove 1 := by revert c; decide

theorem eps_entries (c : Fin 3) : (∀ b, eps (Pi.single c 1) c b = 0) ∧ (∀ a, eps (Pi.single c 1) a c = 0) ∧ (∀ m : Fin 2, eps (Pi.single c 1) (c.succAbove m) (c.succAbove m) = 0) ∧
    eps (Pi.single c 1) (c.succAbove 0) (c.succAbove 1) = -(sgn c : ℂ) ∧ eps (Pi.single c 1) (c.succAbove 1) (c.succAbove 0) = (sgn c : ℂ) := by
  refine ⟨fun b => ?_, fun a => ?_, fun m => ?_, ?_, ?_⟩
  · fin_cases c <;> fin_cases b <;> simp [eps]
  · fin_cases c <;> fin_cases a <;> simp [eps]
  · fin_cases c <;> fin_cases m <;> simp [eps, Fin.succAbove]
  · fin_cases c <;> simp [eps, sgn, Fin.succAbove]
  · fin_cases c <;> simp [eps, sgn, Fin.succAbove]

/-- One family with square one. -/
def fam (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (a : Fin 3) (α : Fin 16) : F →L[ℂ] F := ((√2 : ℝ) : ℂ) • θ α a

theorem sqrt_two_sq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num

variable {θ : Fin 16 → Fin 3 → F →L[ℂ] F} (car : ∀ α β a b y, θ α a (θ β b y) + θ β b (θ α a y) = if α = β ∧ a = b then y else 0) (sa : ∀ α a x y, inner ℂ (θ α a x) y = inner ℂ x (θ α a y))

theorem fam_mul (a b : Fin 3) (α β : Fin 16) (y : F) : fam θ a α (fam θ b β y) = (2 : ℂ) • θ α a (θ β b y) := by
  change ((√2 : ℝ) : ℂ) • θ α a (((√2 : ℝ) : ℂ) • θ β b y) = _
  rw [map_smul, smul_smul, sqrt_two_sq]

include car in
theorem fam_sq (a : Fin 3) (α : Fin 16) (y : F) : fam θ a α (fam θ a α y) = y := by
  have h := car α α a a y
  rw [ite_eq_left ⟨rfl, rfl⟩] at h
  rw [fam_mul, two_smul, h]

include car in
theorem fam_anti {a b : Fin 3} {α β : Fin 16} (h : ¬(α = β ∧ a = b)) (y : F) : fam θ a α (fam θ b β y) = -fam θ b β (fam θ a α y) := by
  have h1 := car α β a b y
  rw [ite_eq_right h] at h1
  rw [fam_mul, fam_mul, ← smul_neg, eq_neg_of_add_eq_zero_left h1]

include sa in
theorem fam_symm (a : Fin 3) (α : Fin 16) (x y : F) : inner ℂ (fam θ a α x) y = inner ℂ x (fam θ a α y) := by
  change inner ℂ (((√2 : ℝ) : ℂ) • θ α a x) y = inner ℂ x (((√2 : ℝ) : ℂ) • θ α a y)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sa]

/-- The occupation numbers for the frozen colour `c`. -/
def occ (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (c : Fin 3) : Fin 16 → F →L[ℝ] F := n (sgn c) (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))

include car in
theorem occ_idem (c : Fin 3) (α : Fin 16) (y : F) : occ θ c α (occ θ c α y) = occ θ c α y :=
  idem (sgn_sq c) (fam_sq car _) (fam_sq car _) (fun _ _ _ => fam_anti car (fun h => ne01 c h.2) _) α y

include car sa in
theorem occ_symm (c : Fin 3) (α : Fin 16) (x y : F) : inner ℝ (occ θ c α x) y = inner ℝ x (occ θ c α y) :=
  symm (fun _ _ _ => fam_anti car (fun h => ne01 c h.2) _) (fam_symm sa _) (fam_symm sa _) α x y

include car in
theorem occ_comm (c : Fin 3) (α β : Fin 16) (y : F) : occ θ c α (occ θ c β y) = occ θ c β (occ θ c α y) :=
  comm (fun _ _ h _ => fam_anti car (fun h1 => h h1.1) _) (fun _ _ h _ => fam_anti car (fun h1 => h h1.1) _) (fun _ _ _ => fam_anti car (fun h => ne01 c h.2) _) α β y

include car in
/-- The frozen field is the number of occupied modes minus eight. -/
theorem field_eq (M : AlgebraData 2) (h8 : ∀ α β, M.gamma 8 α β = if α = β then ((g8 α : ℤ) : ℝ) else 0) (c : Fin 3) (y : F) :
    ∑ p : Fin 16 × Fin 3, ∑ q : Fin 16 × Fin 3, beta M 8 (Pi.single c 1) p q • θ p.1 p.2 (θ q.1 q.2 y) = (2 : ℂ) • (((List.finRange 16).map fun α => occ θ c α y).sum - (8 : ℂ) • y) := by
  have e0 : ∀ α β a b, beta M 8 (Pi.single c 1) (α, a) (β, b) = Complex.I * ((M.gamma 8 α β : ℝ) : ℂ) * eps (Pi.single c 1) a b := fun _ _ _ _ => rfl
  have e1 : ∑ p : Fin 16 × Fin 3, ∑ q : Fin 16 × Fin 3, beta M 8 (Pi.single c 1) p q • θ p.1 p.2 (θ q.1 q.2 y) = ∑ α, ∑ a, ∑ b, (Complex.I * ((g8 α : ℤ) : ℂ) * eps (Pi.single c 1) a b) • θ α a (θ α b y) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [e0, h8, ite_eq_left rfl]; push_cast; rfl
    · intro β _ hβ
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [e0, h8, ite_eq_right (Ne.symm hβ)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have e2 : ∀ α, ∑ a, ∑ b, (Complex.I * ((g8 α : ℤ) : ℂ) * eps (Pi.single c 1) a b) • θ α a (θ α b y) = (-(sgn c : ℂ) * Complex.I) • ((g8 α : ℤ) : ℂ) • fam θ (c.succAbove 0) α (fam θ (c.succAbove 1) α y) := fun α => by
    have anti : ∀ a b : Fin 3, a ≠ b → θ α a (θ α b y) = -θ α b (θ α a y) := fun a b hab => by
      have h := car α α a b y
      rw [ite_eq_right (fun h1 => hab h1.2)] at h; exact eq_neg_of_add_eq_zero_left h
    obtain ⟨z1, z2, z3, z4, z5⟩ := eps_entries c
    rw [fam_mul, Fin.sum_univ_succAbove _ c, Finset.sum_eq_zero fun b _ => by rw [z1, mul_zero, zero_smul], zero_add, Fin.sum_univ_two, Fin.sum_univ_succAbove _ c, Fin.sum_univ_succAbove _ c, Fin.sum_univ_two, Fin.sum_univ_two,
      z2, z2, z3, z3, z4, z5, anti _ _ (ne01 c).symm]
    module
  rw [e1, Finset.sum_congr rfl fun α _ => e2 α, ← Finset.smul_sum]
  have e3 := number (sgn c) (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) y
  have e4 : X (lin (fam θ (c.succAbove 0))) (lin (fam θ (c.succAbove 1))) y = ∑ α, ((g8 α : ℤ) : ℂ) • fam θ (c.succAbove 0) α (fam θ (c.succAbove 1) α y) := by
    unfold X; rw [LinearMap.sum_apply]; rfl
  change _ = (2 : ℂ) • (((List.finRange 16).map fun α => n (sgn c) (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α y).sum - (8 : ℂ) • y)
  rw [e3, e4]; module

include car sa in
/-- The energy of the frozen field at a point. -/
theorem field_energy (M : AlgebraData 2) (h8 : ∀ α β, M.gamma 8 α β = if α = β then ((g8 α : ℤ) : ℝ) else 0) (c : Fin 3) (w : ℝ) (y : F) :
    (inner ℂ y (((1 / 2 * w : ℝ) : ℂ) • ∑ p : Fin 16 × Fin 3, ∑ q : Fin 16 × Fin 3, beta M 8 (Pi.single c 1) p q • θ p.1 p.2 (θ q.1 q.2 y))).re = w * (((List.finRange 16).map fun α => ‖occ θ c α y‖ ^ 2).sum - 8 * ‖y‖ ^ 2) := by
  rw [field_eq car M h8, smul_smul, inner_smul_right, inner_sub_right, inner_smul_right]
  have h1 : ∀ l : List (Fin 16), (inner ℂ y (l.map fun α => occ θ c α y).sum).re = (l.map fun α => ‖occ θ c α y‖ ^ 2).sum := fun l => by
    induction l with
    | nil => simp
    | cons α l ih =>
      rw [List.map_cons, List.sum_cons, inner_add_right, Complex.add_re, ih, List.map_cons, List.sum_cons]
      congr 1
      have h2 : (inner ℂ y (occ θ c α y)).re = inner ℝ y (occ θ c α y) := (real_inner_eq_re_inner ℂ _ _).symm
      rw [h2, ← occ_idem car c α y, ← occ_symm car sa, occ_idem car, real_inner_self_eq_norm_sq]
  have h3 : inner ℂ y y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h4 : ((1 / 2 * w : ℝ) : ℂ) * 2 = ((w : ℝ) : ℂ) := by push_cast; ring
  rw [h4, Complex.re_ofReal_mul, Complex.sub_re, h1, h3]
  congr 2
  rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The projection on the lowest level of the frozen field, as a function. -/
def low (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (c : Fin 3) (y : F) : F := empty (occ θ c) (List.finRange 16) y

/-- Coordinates of the slice on which the oscillator acts. -/
def act (q : Fin 9 × Fin 2) : Prop := q.1 ≠ 8
instance : DecidablePred act := fun q => inferInstanceAs (Decidable (q.1 ≠ 8))

theorem sum_act (φ : Fin 9 × Fin 2 → ℝ) : ∑ i : {q // act q}, φ i.1 = ∑ m : Fin 2, ∑ k ∈ Finset.univ.erase (8 : Fin 9), φ (k, m) := by
  rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_subtype (Finset.univ.erase (8 : Fin 9) ×ˢ (Finset.univ : Finset (Fin 2))) (fun q => by simp [act]) φ]

theorem half_le_C : 1 ≤ 2 * C (Osc act) := by
  unfold C
  have h1 : (1 : ℝ) ≤ 2 ^ (Module.finrank ℝ (Osc act) / 2 : ℝ) := Real.one_le_rpow one_le_two (by positivity)
  nlinarith [Real.pi_gt_three]

include car sa in
/-- The gap at an abstract carrier: `P`, `Z` are the kinetic and the oscillator terms. -/
theorem generic_gap [CompleteSpace F] (M : AlgebraData 2) (h8 : ∀ α β, M.gamma 8 α β = if α = β then ((g8 α : ℤ) : ℝ) else 0) (c : Fin 3) {u : Y → F} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) {ω : ℝ} (hω : 0 < ω)
    (h0 : ∀ s : Par act, low θ c (∫ z : Osc act, g ω z • u (join act (z, s))) = 0) {P Z : Fin 9 → Fin 2 → ℝ}
    (hD : ∀ k m, ∫ y, ‖fderiv ℝ u y (EuclideanSpace.single (k, m) 1) + (ω * y (k, m)) • u y‖ ^ 2 = P k m + ω ^ 2 * Z k m - ω * ∫ y, ‖u y‖ ^ 2)
    {φ : Y → ℂ} (hφ : ∀ y, φ y = inner ℂ (u y) (((1 / 2 * ω : ℝ) : ℂ) • ∑ p : Fin 16 × Fin 3, ∑ q : Fin 16 × Fin 3, beta M 8 (Pi.single c 1) p q • θ p.1 p.2 (θ q.1 q.2 (u y)))) (hi : Integrable φ) :
    ω * ∫ y, ‖u y‖ ^ 2 ≤ 2 * C (Osc act) * (1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase (8 : Fin 9), (P k m + ω ^ 2 * Z k m)) + (∫ y, φ y).re) := by
  have h1 := fibre_gap act (occ_idem car c) (occ_symm car sa c) (occ_comm car c) (List.finRange 16) hu hs hω h0
  have sq : ∀ T : F →L[ℝ] F, Integrable fun y => ‖T (u y)‖ ^ 2 := fun T => by
    have h2 : HasCompactSupport fun y => ‖T (u y)‖ ^ 2 := hs.comp_left (g := fun v : F => ‖T v‖ ^ 2) (by simp)
    exact ((T.continuous.comp hu.continuous).norm.pow 2).integrable_of_hasCompactSupport h2
  have hsum : ∀ l : List (Fin 16), Integrable (fun y => (l.map fun j => ‖occ θ c j (u y)‖ ^ 2).sum) ∧ ∫ y, (l.map fun j => ‖occ θ c j (u y)‖ ^ 2).sum = (l.map fun j => ∫ y, ‖occ θ c j (u y)‖ ^ 2).sum := fun l => by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ⟨(sq _).add ih.1, by rw [integral_add (sq _) ih.1, ih.2]⟩
  have hfield : (∫ y, φ y).re = ω * (((List.finRange 16).map fun j => ∫ y, ‖occ θ c j (u y)‖ ^ 2).sum - 8 * ∫ y, ‖u y‖ ^ 2) := by
    have h2 : (∫ y, φ y).re = ∫ y, (φ y).re := (integral_re hi).symm
    have s1 : Integrable fun y => ‖u y‖ ^ 2 := sq 1
    rw [h2, ← (hsum _).2, ← integral_const_mul, ← integral_sub (hsum _).1 (s1.const_mul 8), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      change (φ y).re = _
      rw [hφ, field_energy car sa M h8])
  set N := ((List.finRange 16).map fun j => ∫ y, ‖occ θ c j (u y)‖ ^ 2).sum
  set A := ∫ y, ‖u y‖ ^ 2
  have hN : 0 ≤ N := List.sum_nonneg fun a ha => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; exact integral_nonneg fun y => sq_nonneg _
  let W : Fin 9 × Fin 2 → ℝ := fun q => ∫ y, ‖fderiv ℝ u y (EuclideanSpace.single q 1) + (ω * y q) • u y‖ ^ 2
  have hW : ∑ i : {q // act q}, W i.1 = (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase (8 : Fin 9), (P k m + ω ^ 2 * Z k m)) - 16 * (ω * A) := by
    rw [sum_act]
    have h3 : ∀ m k, W (k, m) = (P k m + ω ^ 2 * Z k m) - ω * A := fun m k => hD k m
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ (8 : Fin 9)), nsmul_eq_mul]
    push_cast; ring
  have hW0 : 0 ≤ ∑ i : {q // act q}, W i.1 := Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _
  change A ≤ N + C (Osc act) / ω * ∑ i : {q // act q}, W i.1 at h1
  have hC := half_le_C
  have h4 : ω * A ≤ ω * N + C (Osc act) * ∑ i : {q // act q}, W i.1 := by
    have := mul_le_mul_of_nonneg_left h1 hω.le
    have e : ω * (N + C (Osc act) / ω * ∑ i : {q // act q}, W i.1) = ω * N + C (Osc act) * ∑ i : {q // act q}, W i.1 := by field_simp
    rwa [e] at this
  rw [hfield]
  have h5 : 1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase (8 : Fin 9), (P k m + ω ^ 2 * Z k m)) + ω * (N - 8 * A) = 1 / 2 * (∑ i : {q // act q}, W i.1) + ω * N := by rw [hW]; ring
  rw [h5]
  have h6 : 0 ≤ ω * N := mul_nonneg hω.le hN
  nlinarith
end Field

/-! ### The original core. -/

theorem lower_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {P Z v : H} (ω : ℝ) (h : (inner ℂ P Z).im = -(1 / 2) * ‖v‖ ^ 2) : ‖Complex.I • P + (ω : ℂ) • Z‖ ^ 2 = ‖P‖ ^ 2 + ω ^ 2 * ‖Z‖ ^ 2 - ω * ‖v‖ ^ 2 := by
  rw [@norm_add_sq ℂ, norm_smul, norm_smul, Complex.norm_I, one_mul, inner_smul_left, inner_smul_right, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : RCLike.re (starRingEnd ℂ Complex.I * ((ω : ℂ) * inner ℂ P Z)) = ω * (inner ℂ P Z).im := by simp
  rw [h1, h]; ring

variable (r : ℝ) (c : Fin 3)

/-- `∂f + ω x f` on the slice, as a core function. -/
theorem lower_integral (ω : ℝ) (k : Fin 9) (m : Fin 2) (f : SmoothCore 2) :
    ∫ y, ‖fderiv ℝ (fun y => f (emb 8 r c y)) y (EuclideanSpace.single (k, m) 1) + (ω * y (k, m)) • f (emb 8 r c y)‖ ^ 2 =
      (∫ y, ‖momentum (N := 2) k (c.succAbove m) f (emb 8 r c y)‖ ^ 2) + ω ^ 2 * (∫ y, ‖coord (N := 2) k (c.succAbove m) f (emb 8 r c y)‖ ^ 2) - ω * ∫ y, ‖f (emb 8 r c y)‖ ^ 2 := by
  have h1 := canonical_im (sym_momentum 8 r c k m) (sym_coord_unfrozen 8 r c k m) f (core_ccr k (c.succAbove m) f)
  have h2 := lower_norm ω h1
  have h4 : slice 8 r c (Complex.I • momentum (N := 2) k (c.succAbove m) f + (ω : ℂ) • coord (N := 2) k (c.succAbove m) f) = Complex.I • slice 8 r c (momentum (N := 2) k (c.succAbove m) f) + (ω : ℂ) • slice 8 r c (coord (N := 2) k (c.succAbove m) f) := by
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
  rw [← h4, slice_norm_sq, slice_norm_sq, slice_norm_sq, slice_norm_sq] at h2
  rw [← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h3 : fderiv ℝ (fun y => f (emb 8 r c y)) y (EuclideanSpace.single (k, m) 1) + (ω * y (k, m)) • f (emb 8 r c y) = (Complex.I • momentum (N := 2) k (c.succAbove m) f + (ω : ℂ) • coord (N := 2) k (c.succAbove m) f) (emb 8 r c y) := by
    rw [slice_derivative]
    change _ = Complex.I • ((-Complex.I) • coordinateDerivative k (c.succAbove m) f (emb 8 r c y)) + (ω : ℂ) • (((emb 8 r c y (k, c.succAbove m) : ℝ) : ℂ) • f (emb 8 r c y))
    rw [emb_apply, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← Complex.ofReal_mul]
    rfl
  exact congrArg (fun v : Fermion 2 => ‖v‖ ^ 2) h3

theorem comp_emb {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : Boson 2 → G} (h : ContDiff ℝ 1 φ) : ContDiff ℝ 1 fun y => φ (emb 8 r c y) := by
  have h1 : ContDiff ℝ 1 (emb 8 r c) := contDiff_const.add (embIso c).toContinuousLinearMap.contDiff
  exact h.comp h1

theorem pairing_integrable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {T : G → G} (hT : Continuous T) {v : Y → G} (hv : Continuous v) (hs : HasCompactSupport v) : Integrable fun y => inner ℂ (v y) (T (v y)) :=
  (hv.inner (hT.comp hv)).integrable_of_hasCompactSupport (hs.mono fun y hy h0 => hy (by
    change inner ℂ (v y) (T (v y)) = 0
    rw [show v y = 0 from h0, inner_zero_left]))

theorem core_contDiff (f : SmoothCore 2) : ContDiff ℝ 1 (f : Boson 2 → Fermion 2) := f.contDiff.of_le (by simp)

/-! ### The original algebra. The algebra stays a variable: only its component `Γ⁸` and the structure constants enter. -/
section Core
variable (A : AlgebraData 2)

theorem theta_car (α β : Fin 16) (a b : Fin 3) (y : Fermion 2) : A.theta α a (A.theta β b y) + A.theta β b (A.theta α a y) = if α = β ∧ a = b then y else 0 := by
  have h := congrArg (fun T : Fermion 2 →L[ℂ] Fermion 2 => T y) (A.theta_CAR α β a b)
  refine Eq.trans h ?_
  split_ifs
  · rw [one_smul]; rfl
  · rw [zero_nsmul]; rfl

theorem theta_symm (α : Fin 16) (a : Fin 3) (x y : Fermion 2) : inner ℂ (A.theta α a x) y = inner ℂ x (A.theta α a y) := (A.theta_selfAdjoint α a).isSymmetric x y

/-- The component of `f` in the lowest level, for given coordinates `s` along the frozen direction. -/
def component (f : SmoothCore 2) (s : Par act) : Fermion 2 := low A.theta c (∫ z : Osc act, g (√2 * r) z • f (emb 8 r c (join act (z, s))))

theorem component_vanishes (f : SmoothCore 2) (h0 : ∀ s, component r c A f s = 0) : ∀ s : Par act, low A.theta c (∫ z : Osc act, g (√2 * r) z • (fun y => f (emb 8 r c y)) (join act (z, s))) = 0 := h0
theorem field_pairing (hst : ∀ a b d, A.structureConstant a b d = √2 * FCP.BFSSSU2.epsilon3 a b d) (f : SmoothCore 2) (y : Y) : inner ℂ (f (emb 8 r c y)) (A.deformedFermionField 1 0 (rankOne 8 r (Pi.single c 1)) (f (emb 8 r c y))) = inner ℂ (f (emb 8 r c y)) (((1 / 2 * (√2 * r) : ℝ) : ℂ) • ∑ p : Fin 16 × Fin 3, ∑ q : Fin 16 × Fin 3, beta A 8 (Pi.single c 1) p q • A.theta p.1 p.2 (A.theta q.1 q.2 (f (emb 8 r c y)))) :=
    congrArg (inner ℂ (f (emb 8 r c y))) (fermionField_rankOne A hst 8 r (Pi.single c 1) (f (emb 8 r c y)))
theorem field_integrable (f : SmoothCore 2) : Integrable fun y => inner ℂ (f (emb 8 r c y)) (A.deformedFermionField 1 0 (rankOne 8 r (Pi.single c 1)) (f (emb 8 r c y))) := pairing_integrable (A.deformedFermionField 1 0 (rankOne 8 r (Pi.single c 1))).continuous (slice_continuous 8 r c f) (slice_support 8 r c f)

theorem gap_expanded (h8 : ∀ α β, A.gamma 8 α β = if α = β then ((g8 α : ℤ) : ℝ) else 0) (hst : ∀ a b d, A.structureConstant a b d = √2 * FCP.BFSSSU2.epsilon3 a b d)
    (hr : 0 < √2 * r) (f : SmoothCore 2) (h0 : ∀ s, component r c A f s = 0) : (√2 * r) * ∫ y, ‖f (emb 8 r c y)‖ ^ 2 ≤ 2 * C (Osc act) * (1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase (8 : Fin 9), ((∫ y, ‖momentum (N := 2) k (c.succAbove m) f (emb 8 r c y)‖ ^ 2) + (√2 * r) ^ 2 * (∫ y, ‖coord (N := 2) k (c.succAbove m) f (emb 8 r c y)‖ ^ 2))) + (∫ y, inner ℂ (f (emb 8 r c y)) (A.deformedFermionField 1 0 (rankOne 8 r (Pi.single c 1)) (f (emb 8 r c y)))).re) := by
  have hu := comp_emb r c (core_contDiff f)
  have hs := slice_support 8 r c f
  have x1 := component_vanishes r c A f h0
  have x4 := fun k m => lower_integral r c (√2 * r) k m f
  have x2 := field_pairing r c A hst f
  have x3 := field_integrable r c A f
  have k1 := theta_car A
  have k2 := theta_symm A
  exact generic_gap k1 k2 A h8 c hu hs hr x1 x4 x2 x3

theorem energy_expanded (f : SmoothCore 2) : frozenEnergy 8 r c A f = (1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase (8 : Fin 9), ((∫ y, ‖momentum (N := 2) k (c.succAbove m) f (emb 8 r c y)‖ ^ 2) + (√2 * r) ^ 2 * (∫ y, ‖coord (N := 2) k (c.succAbove m) f (emb 8 r c y)‖ ^ 2))) + (∫ y, inner ℂ (f (emb 8 r c y)) (A.deformedFermionField 1 0 (rankOne 8 r (Pi.single c 1)) (f (emb 8 r c y)))).re) := by
  have h2 : (√2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [h2]
  unfold frozenEnergy
  have t1 : ∀ x y z w : ℝ, x = y → z = w → 1/2 * x + z = 1/2 * y + w := by intro _ _ _ _ h h'; rw [h, h']
  refine t1 _ _ _ _ ?_ ?_
  · with_reducible rfl
  · with_reducible rfl

/-- **Gap of the frozen energy**, algebra as a variable. -/
theorem slice_gap_of (h8 : ∀ α β, A.gamma 8 α β = if α = β then ((g8 α : ℤ) : ℝ) else 0) (hst : ∀ a b d, A.structureConstant a b d = √2 * FCP.BFSSSU2.epsilon3 a b d)
    (hr : 0 < r) (f : SmoothCore 2) (h0 : ∀ s, component r c A f s = 0) : √2 * r * ∫ y, ‖f (emb 8 r c y)‖ ^ 2 ≤ 2 * C (Osc act) * frozenEnergy 8 r c A f := by
  rw [energy_expanded]
  exact gap_expanded r c A h8 hst (by positivity) f h0
end Core

theorem gamma8_entry (α β : Fin 16) : FCP.BFSSSU2GaugeG1A.pairedAlgebraData.gamma 8 α β = if α = β then ((g8 α : ℤ) : ℝ) else 0 := by
  change FCP.BFSSGamma9.gamma 8 α β = _
  rw [gamma8, Matrix.diagonal_apply]

/-- **Gap of the original frozen energy**, paired SU(2) model. -/
theorem slice_gap (hr : 0 < r) (f : SmoothCore 2) (h0 : ∀ s, component r c FCP.BFSSSU2GaugeG1A.pairedAlgebraData f s = 0) :
    √2 * r * ∫ y, ‖f (emb 8 r c y)‖ ^ 2 ≤ 2 * C (Osc act) * frozenEnergy 8 r c FCP.BFSSSU2GaugeG1A.pairedAlgebraData f :=
  slice_gap_of r c _ gamma8_entry paired_structureConstant hr f h0

#print axioms field_eq
#print axioms field_energy
#print axioms generic_gap
#print axioms slice_gap
end
end FCP.SliceGap
