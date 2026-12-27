import HalfTurnPhase
import HalfTurnFlow

/-! LOCAL CANDIDATE, not qualified. Obligation D3 of `PROOF_OBLIGATION_ODD`: how rotations act on the slice `x_{·c} = r e_8` and on its Gaussian averages.

The combined half-turn: space by `π` in the plane (8,7), colour by `π` about an axis in the plane of the heavy colours. It fixes the coordinates `s` along the frozen direction only if that axis is perpendicular to `s`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.SliceTurn
noncomputable section
open MeasureTheory OAI.BFSSQuantum FCP.GaussianGap FCP.FibreGap FCP.SliceGap FCP.SliceBound FCP.HalfTurnPhase FCP.HalfTurnFlow

abbrev B := Boson 2

/-- The field of the rotation in the plane `(i, j)`: `x ↦ Σ_a (x_{ia} e_{ja} - x_{ja} e_{ia})`. -/
def fieldLin (i j : Fin 9) : B →ₗ[ℝ] B where
  toFun x := WithLp.toLp 2 fun p => (if p.1 = j then x (i, p.2) else 0) - (if p.1 = i then x (j, p.2) else 0)
  map_add' x y := by apply PiLp.ext; intro p; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' t x := by apply PiLp.ext; intro p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def field (i j : Fin 9) : B →L[ℝ] B := LinearMap.toContinuousLinearMap (fieldLin i j)

theorem field_apply (i j : Fin 9) (x : B) (k : Fin 9) (a : Fin 3) : field i j x (k, a) = (if k = j then x (i, a) else 0) - (if k = i then x (j, a) else 0) := rfl

theorem field_skew (i j : Fin 9) (x : B) : inner ℝ (field i j x) x = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : ∀ k, inner ℝ (field i j x (k, a)) (x (k, a)) = (if k = j then x (i, a) * x (j, a) else 0) - (if k = i then x (j, a) * x (i, a) else 0) := fun k => by
    change x (k, a) * field i j x (k, a) = _
    rw [field_apply]
    by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp only [h1, h2, ite_true, ite_false] <;> (try subst h1) <;> (try subst h2) <;> simp_all <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

theorem field_cube {i j : Fin 9} (h : i ≠ j) (x : B) : field i j (field i j (field i j x)) = -field i j x := by
  apply PiLp.ext; rintro ⟨k, a⟩
  change field i j (field i j (field i j x)) (k, a) = -(field i j x (k, a))
  simp only [field_apply]
  by_cases h1 : k = j
  · subst h1; simp [h, h.symm]
  · by_cases h2 : k = i
    · subst h2; simp [h, h.symm]
    · simp [h1, h2]

/-- `field f` in coordinates. -/
theorem field_sum (i j : Fin 9) (x : B) : field i j x = ∑ a : Fin 3, (x (i, a) • EuclideanSpace.single (j, a) (1 : ℝ) - x (j, a) • EuclideanSpace.single (i, a) (1 : ℝ)) := by
  apply PiLp.ext; rintro ⟨k, a⟩
  rw [field_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_sub, WithLp.ofLp_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_sub_distrib]
  have h : ∀ (l : Fin 9) (y : Fin 3 → ℝ), ∑ b : Fin 3, y b * (if k = l ∧ a = b then (1 : ℝ) else 0) = if k = l then y a else 0 := fun l y => by
    by_cases h1 : k = l <;> simp [h1]
  rw [← h j fun b => x (i, b), ← h i fun b => x (j, b)]

section Slice
variable (r : ℝ) (c : Fin 3)

/-- The oscillator coordinates inside the original space. -/
def ins : Osc act →L[ℝ] B := (embIso c).toContinuousLinearMap.comp (incl act)

theorem emb_join (z : Osc act) (s : Par act) : emb 8 r c (join act (z, s)) = ins c z + emb 8 r c (join act (0, s)) := by
  unfold emb
  rw [join_eq, map_add]
  change _ = embIso c (incl act z) + _
  abel

theorem ins_norm (z : Osc act) : ‖ins c z‖ = ‖z‖ := by
  have h1 : ‖ins c z‖ = ‖incl act z‖ := (embIso c).norm_map _
  have h2 := join_isometry act (0 : Par act) z 0
  rw [join_eq, join_eq act 0, map_zero, zero_add, add_sub_cancel_right, sub_zero] at h2
  rw [h1, h2]

theorem incl_osc (z : Osc act) (q : {q // act q}) : incl act z q.1 = z q := by
  have h := join_osc act (z, (0 : Par act)) q
  rw [join_eq] at h
  have h0 : join act ((0 : Osc act), (0 : Par act)) = 0 := by
    apply PiLp.ext; intro i
    change (if h : act i then (0 : ℝ) else (0 : ℝ)) = 0
    split_ifs <;> rfl
  rwa [h0, add_zero] at h

theorem incl_par (z : Osc act) {q : Fin 9 × Fin 2} (h : ¬act q) : incl act z q = 0 := by
  have h1 : join act (z, (0 : Par act)) q = 0 := by
    change (if h : act q then z ⟨q, h⟩ else (0 : ℝ)) = 0
    rw [dite_eq_right h]
  have h0 : join act ((0 : Osc act), (0 : Par act)) = 0 := by
    apply PiLp.ext; intro i
    change (if h : act i then (0 : ℝ) else (0 : ℝ)) = 0
    split_ifs <;> rfl
  rwa [join_eq, h0, add_zero] at h1

/-- What lies in the oscillator directions. -/
theorem ins_onto (w : B) (h1 : ∀ k, w (k, c) = 0) (h2 : ∀ a, w (8, a) = 0) : ∃ z, ins c z = w := by
  refine ⟨WithLp.toLp 2 fun q => w (q.1.1, c.succAbove q.1.2), ?_⟩
  apply PiLp.ext; rintro ⟨k, a⟩
  rcases Fin.eq_self_or_eq_succAbove c a with h | ⟨m, h⟩
  · subst h
    exact (embLin_frozen a _ k).trans (h1 k).symm
  · subst h
    refine (embLin_apply c _ k m).trans ?_
    by_cases hk : k = 8
    · subst hk; rw [h2]; exact incl_par _ (by simp [act])
    · exact incl_osc _ ⟨(k, m), hk⟩

theorem ins_frozen (z : Osc act) (k : Fin 9) : ins c z (k, c) = 0 := embLin_frozen c _ k
theorem ins_eight (z : Osc act) (a : Fin 3) : ins c z (8, a) = 0 := by
  rcases Fin.eq_self_or_eq_succAbove c a with h | ⟨m, h⟩
  · subst h; exact ins_frozen a z 8
  · subst h; exact (embLin_apply c _ 8 m).trans (incl_par _ (by simp [act]))

/-- The rest of the slice point lies in row 8. -/
theorem rest_row (s : Par act) {k : Fin 9} (hk : k ≠ 8) (a : Fin 3) : emb 8 r c (join act (0, s)) (k, a) = 0 := by
  rcases Fin.eq_self_or_eq_succAbove c a with h | ⟨m, h⟩
  · subst h
    change (FCP.FrozenSource.rankOne 8 r (Pi.single a 1)) (k, a) + embLin a _ (k, a) = 0
    rw [embLin_frozen, add_zero]
    change (if k = 8 then _ else (0 : ℝ)) = 0
    exact ite_eq_right hk
  · subst h
    rw [emb_apply]
    exact join_osc act ((0 : Osc act), s) ⟨(k, m), hk⟩

theorem rest_frozen (s : Par act) : emb 8 r c (join act (0, s)) (8, c) = r := by
  change (FCP.FrozenSource.rankOne 8 r (Pi.single c 1)) (8, c) + embLin c _ (8, c) = r
  rw [embLin_frozen, add_zero]
  change (if (8 : Fin 9) = 8 then r * (Pi.single c (1 : ℝ) : Fin 3 → ℝ) c else 0) = r
  rw [ite_eq_left rfl, Pi.single_eq_same, mul_one]

/-- The two coordinates along the frozen direction. -/
def par (s : Par act) (m : Fin 2) : ℝ := s ⟨(8, m), by simp [act]⟩

theorem rest_heavy (s : Par act) (m : Fin 2) : emb 8 r c (join act (0, s)) (8, c.succAbove m) = par s m := by
  rw [emb_apply]
  change (if h : act (8, m) then (0 : ℝ) else s ⟨(8, m), h⟩) = _
  rw [dite_eq_right (by simp [act])]; rfl

/-- A linear map that keeps the oscillator directions acts on them. -/
theorem lift_map {S : B →L[ℝ] B} (hS : ∀ z, ∃ z', ins c z' = S (ins c z)) : ∃ T : Osc act →L[ℝ] Osc act, ∀ z, ins c (T z) = S (ins c z) := by
  have inj : ∀ w, ContinuousLinearMap.adjoint (ins c) (ins c w) = w := fun w => by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (⟨(ins c).toLinearMap, ins_norm c⟩ : Osc act →ₗᵢ[ℝ] B).inner_map_map w v
  refine ⟨(ContinuousLinearMap.adjoint (ins c)).comp (S.comp (ins c)), fun z => ?_⟩
  obtain ⟨z', h⟩ := hS z
  change ins c (ContinuousLinearMap.adjoint (ins c) (S (ins c z))) = _
  rw [← h, inj]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Gaussian average over the oscillator directions. -/
def avg (ω : ℝ) (φ : B → F) (s : Par act) : F := ∫ z : Osc act, g ω z • φ (emb 8 r c (join act (z, s)))

omit [NormedSpace ℂ F] in
theorem along_support {φ : B → F} (hs : HasCompactSupport φ) (s : Par act) : HasCompactSupport fun z : Osc act => φ (emb 8 r c (join act (z, s))) := by
  have h : Isometry fun z : Osc act => emb 8 r c (join act (z, s)) := (emb_isometry 8 r c).comp (Isometry.of_dist_eq fun z z' => by rw [dist_eq_norm, dist_eq_norm, join_isometry])
  exact hs.comp_isClosedEmbedding h.isClosedEmbedding

theorem along_diff {φ : B → F} (h : ContDiff ℝ 1 φ) (s : Par act) : ContDiff ℝ 1 fun z : Osc act => φ (emb 8 r c (join act (z, s))) := by
  have e : (fun z : Osc act => φ (emb 8 r c (join act (z, s)))) = fun z => φ (ins c z + emb 8 r c (join act (0, s))) := funext fun z => by rw [emb_join]
  rw [e]; exact h.comp ((ins c).contDiff.add contDiff_const)

theorem avg_integrable (ω : ℝ) {φ : B → F} (h : Continuous φ) (hs : HasCompactSupport φ) (s : Par act) : Integrable fun z : Osc act => g ω z • φ (emb 8 r c (join act (z, s))) := by
  have h1 : Continuous fun z : Osc act => φ (emb 8 r c (join act (z, s))) := h.comp ((emb_isometry 8 r c).continuous.comp ((join_continuous act).comp (by fun_prop)))
  have h2 : Continuous (g ω : Osc act → ℝ) := by unfold g; fun_prop
  exact (h2.smul h1).integrable_of_hasCompactSupport (along_support r c hs s).smul_left

/-- **Rotations fixing axis 8 do not change the average**, infinitesimal form. -/
theorem avg_field (ω : ℝ) {f : B → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {i j : Fin 9} (hi : i ≠ 8) (hj : j ≠ 8) (s : Par act) : avg r c ω (fun x => fderiv ℝ f x (field i j x)) s = 0 := by
  obtain ⟨T, hT⟩ := lift_map c (S := field i j) fun z => ins_onto c _ (fun k => by rw [field_apply, ins_frozen, ins_frozen]; simp) fun a => by rw [field_apply, ite_eq_right (Ne.symm hj), ite_eq_right (Ne.symm hi), sub_zero]
  have h0 : field i j (emb 8 r c (join act (0, s))) = 0 := by
    apply PiLp.ext; rintro ⟨k, a⟩
    rw [field_apply, rest_row r c s hi, rest_row r c s hj]; simp
  have h1 := skew_average (B := T) (fun z => by
    have h2 := (⟨(ins c).toLinearMap, ins_norm c⟩ : Osc act →ₗᵢ[ℝ] B).inner_map_map (T z) z
    rw [← h2]
    change inner ℝ (ins c (T z)) (ins c z) = 0
    rw [hT]; exact field_skew i j _) ω (along_diff r c hf s) (along_support r c hs s)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) h1
  change g ω z • fderiv ℝ f (emb 8 r c (join act (z, s))) (field i j (emb 8 r c (join act (z, s)))) = g ω z • fderiv ℝ (fun z : Osc act => f (emb 8 r c (join act (z, s)))) z (T z)
  congr 1
  have e : (fun z : Osc act => f (emb 8 r c (join act (z, s)))) = fun z => f (ins c z + emb 8 r c (join act (0, s))) := funext fun z => by rw [emb_join]
  have h3 : HasFDerivAt (fun z : Osc act => f (ins c z + emb 8 r c (join act (0, s)))) ((fderiv ℝ f (ins c z + emb 8 r c (join act (0, s)))).comp (ins c)) z :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp z ((ins c).hasFDerivAt.add_const _)
  rw [e, h3.fderiv, emb_join, map_add, h0, add_zero]
  change _ = fderiv ℝ f _ (ins c (T z))
  rw [hT]

/-- **An isometry that keeps the slice and fixes `s` does not change the average.** -/
theorem avg_isometry (ω : ℝ) (φ : B → F) (S : B →ₗᵢ[ℝ] B) (s : Par act) (h1 : ∀ z, ∃ z', ins c z' = S (ins c z)) (h2 : S (emb 8 r c (join act (0, s))) = emb 8 r c (join act (0, s))) : avg r c ω (fun x => φ (S x)) s = avg r c ω φ s := by
  obtain ⟨T, hT⟩ := lift_map c (S := S.toContinuousLinearMap) h1
  have hn : ∀ z, ‖T z‖ = ‖z‖ := fun z => by rw [← ins_norm c, hT]; exact (S.norm_map _).trans (ins_norm c z)
  let T' : Osc act ≃ₗᵢ[ℝ] Osc act := (⟨T.toLinearMap, hn⟩ : Osc act →ₗᵢ[ℝ] Osc act).toLinearIsometryEquiv rfl
  have h3 := T'.measurePreserving.integral_comp T'.toHomeomorph.measurableEmbedding (fun z : Osc act => g ω z • φ (emb 8 r c (join act (z, s))))
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) h3
  change g ω z • φ (S (emb 8 r c (join act (z, s)))) = g ω (T z) • φ (emb 8 r c (join act (T z, s)))
  have e1 : g ω (T z) = g ω z := by unfold g; rw [hn]
  have e2 : S (emb 8 r c (join act (z, s))) = emb 8 r c (join act (T z, s)) := by
    rw [emb_join r c z, emb_join r c (T z), map_add, h2]
    exact congrArg (· + _) (hT z).symm
  rw [e1, e2]
end Slice

/-- `-1` on the axes 7 and 8. -/
def sg (k : Fin 9) : ℝ := if k = 7 ∨ k = 8 then -1 else 1

theorem flip_eq (x : B) (k : Fin 9) (a : Fin 3) : (x + (2 : ℝ) • field 8 7 (field 8 7 x)) (k, a) = sg k * x (k, a) := by
  change x (k, a) + 2 * field 8 7 (field 8 7 x) (k, a) = _
  simp only [field_apply, sg]
  by_cases h1 : k = 7
  · subst h1; simp; ring
  · by_cases h2 : k = 8
    · subst h2; simp; ring
    · simp [h1, h2]

/-- **The combined half-turn keeps the slice, and fixes `s` when the colour axis is perpendicular to `s`.** -/
theorem combined (r : ℝ) (c : Fin 3) {u v : ℝ} (s : Par act) (hs : u * par s 0 + v * par s 1 = 0) (S : B → B) (hS : ∀ x k a, S x (k, a) = sg k * ∑ b : Fin 3, turnMatrix (axis c u v) a b * x (k, b)) :
    (∀ z, ∃ z', ins c z' = S (ins c z)) ∧ S (emb 8 r c (join act (0, s))) = emb 8 r c (join act (0, s)) := by
  refine ⟨fun z => ins_onto c _ (fun k => ?_) fun a => ?_, ?_⟩
  · rw [hS, Fin.sum_univ_succAbove _ c, ins_frozen, Fin.sum_univ_two]
    simp [turnMatrix, axis_frozen, (Fin.succAbove_ne c _).symm]
  · rw [hS]; simp only [ins_eight, mul_zero, Finset.sum_const_zero]
  · apply PiLp.ext; rintro ⟨k, a⟩
    rw [hS]
    by_cases hk : k = 8
    · subst hk
      rw [Fin.sum_univ_succAbove _ c, Fin.sum_univ_two, rest_frozen, rest_heavy, rest_heavy]
      have h8 : sg 8 = -1 := by simp [sg]
      rw [h8]
      simp only [turnMatrix, axis_frozen, axis_heavy, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
      rcases Fin.eq_self_or_eq_succAbove c a with h | ⟨m, h⟩
      · subst h
        rw [rest_frozen, axis_frozen]; simp [(Fin.succAbove_ne a _).symm]
      · subst h
        rw [rest_heavy, axis_heavy]
        fin_cases m
        · have n1 : c.succAbove 0 ≠ c := Fin.succAbove_ne c 0
          change -1 * (-(if c.succAbove 0 = c then 1 else 0) * r + ((2 * u * u - if c.succAbove 0 = c.succAbove 0 then 1 else 0) * par s 0 + (2 * u * v - if c.succAbove 0 = c.succAbove 1 then 1 else 0) * par s 1)) = par s 0
          rw [ite_eq_right n1, ite_eq_right (ne01 c), ite_eq_left rfl]; linear_combination (-2 * u) * hs
        · have n1 : c.succAbove 1 ≠ c := Fin.succAbove_ne c 1
          change -1 * (-(if c.succAbove 1 = c then 1 else 0) * r + ((2 * v * u - if c.succAbove 1 = c.succAbove 0 then 1 else 0) * par s 0 + (2 * v * v - if c.succAbove 1 = c.succAbove 1 then 1 else 0) * par s 1)) = par s 1
          rw [ite_eq_right n1, ite_eq_right (ne01 c).symm, ite_eq_left rfl]; linear_combination (-2 * v) * hs
    · simp only [rest_row r c s hk, mul_zero, Finset.sum_const_zero]

#print axioms avg_field
#print axioms avg_isometry
#print axioms combined
end
end FCP.SliceTurn
