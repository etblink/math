import TurnedLevel
import SliceGap

/-! LOCAL CANDIDATE, not qualified. Obligation D3 of `PROOF_OBLIGATION_ODD`, colour part, fermions only.

The genuine gauge action of the colour half-turn about an axis in the plane of the two heavy colours equals `half`, the product of 32 Majoranas, with no sign left open. Both operators transform the 48 Majoranas in the same way, so by irreducibility they differ by a number; both fix the Fock vacuum, so the number is one. The vacuum is used for the phase only: it need not lie in the lowest level. -/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace FCP.HalfTurnPhase
noncomputable section
open FCP.LowestLevel FCP.LevelSymmetry FCP.TurnedLevel FCP.SliceGap

section Ends
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {b c : Fin 16 → Module.End ℂ V}

/-- An operator that anticommutes with one factor and commutes with the others anticommutes with the product. -/
theorem prod_twist (m : Module.End ℂ V) (D : Fin 16 → Module.End ℂ V) (β : Fin 16) (h1 : ∀ α, α ≠ β → m * D α = D α * m) (h2 : m * D β = -(D β * m)) :
    ∀ l : List (Fin 16), l.Nodup → m * (l.map D).prod = if β ∈ l then -((l.map D).prod * m) else (l.map D).prod * m := by
  intro l; induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hn
    rw [List.nodup_cons] at hn
    have h3 := ih hn.2
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    by_cases hx : x = β
    · subst hx
      rw [ite_eq_right hn.1] at h3
      rw [h2, ite_eq_left List.mem_cons_self, neg_mul, mul_assoc, h3, mul_assoc]
    · rw [h1 x hx, mul_assoc, h3]
      by_cases hl : β ∈ l
      · rw [ite_eq_left hl, ite_eq_left (List.mem_cons_of_mem _ hl), mul_neg, mul_assoc]
      · rw [ite_eq_right hl, ite_eq_right (by rw [List.mem_cons, not_or]; exact ⟨Ne.symm hx, hl⟩), mul_assoc]

theorem prod_commute (m : Module.End ℂ V) (D : Fin 16 → Module.End ℂ V) (h : ∀ α, m * D α = D α * m) (l : List (Fin 16)) : m * (l.map D).prod = (l.map D).prod * m := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.prod_cons, ← mul_assoc, h, mul_assoc, ih, mul_assoc]

variable (sb : ∀ α, b α * b α = 1) (cb : ∀ α β, α ≠ β → b α * b β = -(b β * b α)) (sc : ∀ α, c α * c α = 1) (cc : ∀ α β, α ≠ β → c α * c β = -(c β * c α)) (cbc : ∀ α β, b α * c β = -(c β * b α))

include cb cbc in
theorem half_first (β : Fin 16) : b β * half b c = -(half b c * b β) := by
  have h := prod_twist (b β) (fun α => b α * c α) β (fun α h => ?_) ?_ (List.finRange 16) (List.nodup_finRange 16)
  · rw [ite_eq_left (List.mem_finRange β)] at h; exact h
  · have h1 : b α * c α * b β = -(b α * b β * c α) := by rw [mul_assoc, mul_assoc, cbc β α]; simp
    rw [h1, cb α β h, neg_mul, neg_neg, mul_assoc]
  · have h1 : b β * c β * b β = -(b β * b β * c β) := by rw [mul_assoc, mul_assoc, cbc β β]; simp
    rw [h1, neg_neg, mul_assoc]

include cc cbc in
theorem half_second (β : Fin 16) : c β * half b c = -(half b c * c β) := by
  have h := prod_twist (c β) (fun α => b α * c α) β (fun α h => ?_) ?_ (List.finRange 16) (List.nodup_finRange 16)
  · rw [ite_eq_left (List.mem_finRange β)] at h; exact h
  · have h1 : c β * b α = -(b α * c β) := by rw [cbc α β, neg_neg]
    rw [← mul_assoc, h1, neg_mul, mul_assoc, cc β α (Ne.symm h)]; simp [mul_assoc]
  · have h1 : c β * b β = -(b β * c β) := by rw [cbc β β, neg_neg]
    rw [← mul_assoc, h1, neg_mul]

theorem half_third (m : Module.End ℂ V) (h1 : ∀ α, m * b α = -(b α * m)) (h2 : ∀ α, m * c α = -(c α * m)) : m * half b c = half b c * m := by
  refine prod_commute m (fun α => b α * c α) (fun α => ?_) (List.finRange 16)
  rw [← mul_assoc, h1, neg_mul, mul_assoc, h2]; simp [mul_assoc]

include sb sc cbc in
/-- **The product fixes a vector on which it cancels in pairs.** The pairs are neighbours in the order of the product. -/
theorem half_vacuum {Ω : V} (h : ∀ j : Fin 8, (b ⟨2 * j.1, by omega⟩ * c ⟨2 * j.1, by omega⟩ + b ⟨2 * j.1 + 1, by omega⟩ * c ⟨2 * j.1 + 1, by omega⟩) Ω = 0) : half b c Ω = Ω := by
  have sq : ∀ α y, (b α * c α) ((b α * c α) y) = -y := fun α y => by
    have h1 : b α * c α * (b α * c α) = -1 := by
      calc _ = b α * (c α * b α) * c α := by simp only [mul_assoc]
        _ = -(b α * b α * (c α * c α)) := by rw [show c α * b α = -(b α * c α) by rw [cbc, neg_neg]]; simp [mul_assoc]
        _ = _ := by rw [sb, sc, one_mul]
    exact congrArg (fun T : Module.End ℂ V => T y) h1
  have pair : ∀ j : Fin 8, (b ⟨2 * j.1, by omega⟩ * c ⟨2 * j.1, by omega⟩) ((b ⟨2 * j.1 + 1, by omega⟩ * c ⟨2 * j.1 + 1, by omega⟩) Ω) = Ω := fun j => by
    have h1 := h j
    rw [LinearMap.add_apply, add_eq_zero_iff_eq_neg'] at h1
    rw [h1, map_neg, sq, neg_neg]
  have e : half b c Ω = (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 16)).map fun α => b α * c α).prod Ω := rfl
  have p0 := pair 0; have p1 := pair 1; have p2 := pair 2; have p3 := pair 3; have p4 := pair 4; have p5 := pair 5; have p6 := pair 6; have p7 := pair 7
  rw [e]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply]
  simp only [Module.End.mul_apply] at p0 p1 p2 p3 p4 p5 p6 p7
  erw [p7, p6, p5, p4, p3, p2, p1, p0]
end Ends

section Phase
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {θ : Fin 16 → Fin 3 → F →L[ℂ] F} (car : ∀ α β a b y, θ α a (θ β b y) + θ β b (θ α a y) = if α = β ∧ a = b then y else 0)

/-- The colour axis `u e_a + v e_b`, where `a`, `b` are the two colours other than `c`. -/
def axis (c : Fin 3) (u v : ℝ) : Fin 3 → ℝ := Fin.insertNth (α := fun _ => ℝ) c 0 ![u, v]

theorem axis_frozen (c : Fin 3) (u v : ℝ) : axis c u v c = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) c 0 ![u, v]
theorem axis_heavy (c : Fin 3) (u v : ℝ) (i : Fin 2) : axis c u v (c.succAbove i) = ![u, v] i := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) c 0 ![u, v] i

/-- The half-turn about `m` on colour vectors, `2 m mᵀ - 1`. -/
def turnMatrix (m : Fin 3 → ℝ) (A B : Fin 3) : ℝ := 2 * m A * m B - if A = B then 1 else 0

/-- The product for the half-turn about `axis c u v`. -/
def halfAbout (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (c : Fin 3) (u v : ℝ) : Module.End ℂ F := half (lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) (lin (fam θ c))

variable (c : Fin 3) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1)

include car in
theorem sq_fam (a : Fin 3) (α : Fin 16) (y : F) : fam θ a α (fam θ a α y) = y := fam_sq car a α y
include car in
theorem anti_fam {a b : Fin 3} (h : a ≠ b) (α β : Fin 16) (y : F) : fam θ a α (fam θ b β y) = -fam θ b β (fam θ a α y) := fam_anti car (fun k => h k.2) y
include car in
theorem anti_same (a : Fin 3) (α β : Fin 16) (h : α ≠ β) (y : F) : fam θ a α (fam θ a β y) = -fam θ a β (fam θ a α y) := fam_anti car (fun k => h k.1) y

include car in
theorem half_ta (α : Fin 16) (y : F) : halfAbout θ c u v (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α y) = ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α (halfAbout θ c u v y) := by
  have h := half_third (b := lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) (c := lin (fam θ c)) (lin (ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1))) α)
    (fun β => LinearMap.ext fun y => tab_anti (sq_fam car _) (sq_fam car _) (anti_fam car (ne01 c)) (anti_same car _) (anti_same car _) α β y)
    (fun β => LinearMap.ext fun y => by
      change ta u v _ _ α (fam θ c β y) = -fam θ c β (ta u v _ _ α y)
      simp only [ta_apply, map_add, map_smul, anti_fam car (Fin.succAbove_ne c _) α β y]; module)
  exact (congrArg (fun T : Module.End ℂ F => T y) h).symm

include car in
theorem half_tb (α : Fin 16) (y : F) : halfAbout θ c u v (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α y) = -tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α (halfAbout θ c u v y) := by
  have h := half_first (b := lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) (c := lin (fam θ c))
    (fun α β hh => LinearMap.ext fun y => tb_anti (anti_fam car (ne01 c)) (anti_same car _) (anti_same car _) α β hh y)
    (fun α β => LinearMap.ext fun y => by
      change tb u v _ _ α (fam θ c β y) = -fam θ c β (tb u v _ _ α y)
      simp only [tb_apply, map_sub, map_smul, anti_fam car (Fin.succAbove_ne c _) α β y]; module) α
  have h2 := congrArg (fun T : Module.End ℂ F => T y) h
  exact (neg_eq_iff_eq_neg.mpr h2).symm

include car in
theorem half_c (α : Fin 16) (y : F) : halfAbout θ c u v (fam θ c α y) = -fam θ c α (halfAbout θ c u v y) := by
  have h := half_second (b := lin (tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)))) (c := lin (fam θ c))
    (fun α β hh => LinearMap.ext fun y => anti_same car c α β hh y)
    (fun α β => LinearMap.ext fun y => by
      change tb u v _ _ α (fam θ c β y) = -fam θ c β (tb u v _ _ α y)
      simp only [tb_apply, map_sub, map_smul, anti_fam car (Fin.succAbove_ne c _) α β y]; module) α
  have h2 := congrArg (fun T : Module.End ℂ F => T y) h
  exact (neg_eq_iff_eq_neg.mpr h2).symm

include car huv in
/-- The product turns the Majoranas by the half-turn about the axis. -/
theorem half_covariant (α : Fin 16) (A : Fin 3) (y : F) : halfAbout θ c u v (fam θ A α y) = ∑ B, (turnMatrix (axis c u v) A B : ℂ) • fam θ B α (halfAbout θ c u v y) := by
  have hU : (u : ℂ) * u + (v : ℂ) * v = 1 := unit huv
  have e0 : ∀ z, fam θ (c.succAbove 0) α z = (u : ℂ) • ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α z - (v : ℂ) • tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α z := fun z => by
    have h3 := congrArg (fun w : ℂ => w • fam θ (c.succAbove 0) α z) hU
    simp only [one_smul, add_smul] at h3
    refine Eq.trans h3.symm ?_
    rw [ta_apply, tb_apply]; module
  have e1 : ∀ z, fam θ (c.succAbove 1) α z = (v : ℂ) • ta u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α z + (u : ℂ) • tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) α z := fun z => by
    have h3 := congrArg (fun w : ℂ => w • fam θ (c.succAbove 1) α z) hU
    simp only [one_smul, add_smul] at h3
    refine Eq.trans h3.symm ?_
    rw [ta_apply, tb_apply]; module
  have n1 : c.succAbove 0 ≠ c := Fin.succAbove_ne c _
  have n2 : c.succAbove 1 ≠ c := Fin.succAbove_ne c _
  rw [Fin.sum_univ_succAbove _ c, Fin.sum_univ_two]
  rcases Fin.eq_self_or_eq_succAbove c A with h | ⟨i, h⟩
  · subst h
    simp only [turnMatrix, axis_frozen, half_c car, n1.symm, n2.symm, ite_false, ite_true, mul_zero, zero_mul, zero_sub, sub_zero]; simp
  · subst h
    have hu2 : (u : ℂ) * u = 1 - (v : ℂ) * v := by linear_combination hU
    fin_cases i
    · change halfAbout θ c u v (fam θ (c.succAbove 0) α y) = _
      nth_rewrite 1 [e0]
      rw [map_sub, map_smul, map_smul, half_ta car, half_tb car]
      simp only [turnMatrix, axis_frozen, axis_heavy, ta_apply, tb_apply, Fin.zero_eta, n1, ne01 c, ite_false, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      match_scalars <;> first | ring1 | linear_combination hU | linear_combination -hU
    · change halfAbout θ c u v (fam θ (c.succAbove 1) α y) = _
      nth_rewrite 1 [e1]
      rw [map_add, map_smul, map_smul, half_ta car, half_tb car]
      simp only [turnMatrix, axis_frozen, axis_heavy, ta_apply, tb_apply, Fin.mk_one, n2, (ne01 c).symm, ite_false, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      match_scalars <;> first | ring1 | linear_combination hU | linear_combination -hU

include car huv in
/-- **No sign is left open.** `T` turns the Majoranas by the half-turn about the axis and fixes a nonzero vector on which the Majoranas cancel in pairs. Then `T` is the product. -/
theorem phase (hirr : ∀ W : Submodule ℂ F, (∀ α A, ∀ w ∈ W, θ α A w ∈ W) → W = ⊥ ∨ W = ⊤) {T : Module.End ℂ F} (hT : ∀ α A y, T (θ α A y) = ∑ B, (turnMatrix (axis c u v) A B : ℂ) • θ α B (T y))
    {Ω : F} (h0 : Ω ≠ 0) (hΩ : T Ω = Ω) (hp : ∀ (j : Fin 8) (A B : Fin 3), A ≠ B → θ ⟨2 * j.1, by omega⟩ A (θ ⟨2 * j.1, by omega⟩ B Ω) + θ ⟨2 * j.1 + 1, by omega⟩ A (θ ⟨2 * j.1 + 1, by omega⟩ B Ω) = 0) : T = halfAbout θ c u v := by
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hH : ∀ α A y, halfAbout θ c u v (θ α A y) = ∑ B, (turnMatrix (axis c u v) A B : ℂ) • θ α B (halfAbout θ c u v y) := fun α A y => by
    have h1 := half_covariant car c huv α A y
    change halfAbout θ c u v (((√2 : ℝ) : ℂ) • θ α A y) = ∑ B, (turnMatrix (axis c u v) A B : ℂ) • ((√2 : ℝ) : ℂ) • θ α B (halfAbout θ c u v y) at h1
    rw [map_smul] at h1
    simp only [smul_comm _ ((√2 : ℝ) : ℂ)] at h1
    rw [← Finset.smul_sum] at h1
    exact smul_right_injective F hs h1
  have hv : halfAbout θ c u v Ω = Ω := by
    refine half_vacuum (fun α => LinearMap.ext fun y => tb_sq (sq_fam car _) (sq_fam car _) (anti_fam car (ne01 c)) huv α y) (fun α => LinearMap.ext fun y => sq_fam car c α y) (fun α β => LinearMap.ext fun y => ?_) (fun j => ?_)
    · change tb u v _ _ α (fam θ c β y) = -fam θ c β (tb u v _ _ α y)
      simp only [tb_apply, map_sub, map_smul, anti_fam car (Fin.succAbove_ne c _) α β y]; module
    · change tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) _ (fam θ c _ Ω) + tb u v (fam θ (c.succAbove 0)) (fam θ (c.succAbove 1)) _ (fam θ c _ Ω) = 0
      rw [tb_apply, tb_apply]
      simp only [fam_mul]
      have p0 := hp j _ _ (Fin.succAbove_ne c 0)
      have p1 := hp j _ _ (Fin.succAbove_ne c 1)
      rw [add_eq_zero_iff_eq_neg'] at p0 p1
      rw [p0, p1]; module
  let W : Submodule ℂ F := LinearMap.eqLocus T (halfAbout θ c u v)
  have hW : ∀ α A, ∀ w ∈ W, θ α A w ∈ W := fun α A w hw => by
    have hw' : T w = halfAbout θ c u v w := hw
    change T (θ α A w) = halfAbout θ c u v (θ α A w)
    rw [hT, hH, hw']
  have hm : Ω ∈ W := by change T Ω = halfAbout θ c u v Ω; rw [hΩ, hv]
  rcases hirr W hW with h | h
  · rw [h] at hm; exact absurd ((Submodule.mem_bot ℂ).mp hm) h0
  · refine LinearMap.ext fun y => ?_
    have hy : y ∈ W := h ▸ Submodule.mem_top
    exact hy

theorem axis_unit : ∑ b, axis c u v b ^ 2 = u ^ 2 + v ^ 2 := by
  rw [Fin.sum_univ_succAbove _ c, Fin.sum_univ_two, axis_frozen, axis_heavy, axis_heavy]; simp
end Phase
#print axioms half_covariant
#print axioms half_vacuum
#print axioms phase
end
end FCP.HalfTurnPhase
