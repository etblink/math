import PotOp

/-! LOCAL CANDIDATE, not qualified. The potential correction at a diagonal point.

**`cv_diag`**: `i Σ_s T_s(σ) B_s(σ) = 2 σ₀σ₁σ₂ X(Γ ⊗ 1) - Σ_j σ_j (|σ|² - σ_j²) K_j` with `Γ = γ⁸γ⁷γ⁰`, from the products of the three integer gamma
matrices (kernel) and the antisymmetry of the bilinears. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.PotOp
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin FCP.CarBilinear
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape FCP.MatField FCP.PairCov FCP.LineRule FCP.WardDiag FCP.BetaParity
open FCP.TriangleGauge (sp)
open FCP.ChargeProjectors (e1 e2 e3)
open scoped InnerProductSpace

/-- `γ_a γ_B γ_C`, integer entries. -/
def q3 (a B C : Fin 3) (b b' : Fin 16) : ℤ := e3 (sp a) (sp B) (sp C) b b'
theorem q_aac : ∀ a c : Fin 3, ∀ b b', q3 a a c b b' = e1 (sp c) b b' := by decide +kernel
theorem q_aca : ∀ a c : Fin 3, a ≠ c → ∀ b b', q3 a c a b b' = -e1 (sp c) b b' := by decide +kernel
theorem q_abc : ∀ a B C : Fin 3, a ≠ B → B ≠ C → a ≠ C → ∀ b b', q3 a B C b b' = eps a B C * q3 0 1 2 b b' := by decide +kernel
theorem q_skew : ∀ b b', q3 0 1 2 b' b = -q3 0 1 2 b b' := by decide +kernel
theorem e1_sym : ∀ (i : Fin 9) b b', e1 i b' b = e1 i b b' := by decide +kernel
theorem e1_sum (i : Fin 9) (b : Fin 16) (f : Fin 16 → ℤ) : ∑ s, e1 i b s * f s = FCP.ChargeProjectors.sg i b * f (FCP.ChargeProjectors.tg i b) := by
  rw [sum_eq_single (FCP.ChargeProjectors.tg i b) (fun s _ h => by unfold FCP.ChargeProjectors.e1; rw [ite_eq_right (Ne.symm h), zero_mul]) (fun h => absurd (mem_univ _) h)]
  unfold FCP.ChargeProjectors.e1; rw [ite_eq_left rfl]
theorem q_mul (i j k : Fin 9) (b b' : Fin 16) : ∑ s, e1 i s b * ∑ t, e1 j s t * e1 k t b' = e3 i j k b b' := by
  simp only [e1_sum]
  rw [sum_congr rfl fun s _ => by rw [e1_sym i b s], e1_sum]
  unfold FCP.ChargeProjectors.e1 e3; split_ifs <;> ring

/-- The coefficient matrix. -/
def Nm (σ : Fin 3 → ℝ) (x y : Idx) : ℝ := ∑ B, ∑ C, σ x.2 * σ B * σ C * (eps y.2 B C : ℝ) * (q3 x.2 B C x.1 y.1 : ℝ)
/-- `Γ ⊗ 1`. -/
def G3 : Matrix Idx Idx ℂ := fun x y => if x.2 = y.2 then (q3 0 1 2 x.1 y.1 : ℂ) else 0

theorem Nm_skew (σ : Fin 3 → ℝ) (b b' : Fin 16) (a A : Fin 3) : Nm σ (b, a) (b', A) - Nm σ (b', A) (b, a) =
    4 * (σ 0 * σ 1 * σ 2) * (if a = A then (q3 0 1 2 b b' : ℝ) else 0) - 2 * ∑ j, σ j * (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 - σ j ^ 2) * ((e1 (sp j) b b' : ℝ) * (eps j a A : ℝ)) := by
  have h1 : ∀ a c b b', (q3 a a c b b' : ℝ) = e1 (sp c) b b' := fun a c b b' => by rw [q_aac]
  have h2 : ∀ a c, a ≠ c → ∀ b b', (q3 a c a b b' : ℝ) = -e1 (sp c) b b' := fun a c h b b' => by rw [q_aca a c h]; push_cast; rfl
  have h3 : ∀ a B C, a ≠ B → B ≠ C → a ≠ C → ∀ b b', (q3 a B C b b' : ℝ) = eps a B C * q3 0 1 2 b b' := fun a B C h h' h'' b b' => by rw [q_abc a B C h h' h'']; push_cast; rfl
  have s1 : ∀ i, (e1 i b' b : ℝ) = e1 i b b' := fun i => by rw [e1_sym]
  have s2 : (q3 0 1 2 b' b : ℝ) = -q3 0 1 2 b b' := by rw [q_skew]; push_cast; rfl
  unfold Nm
  simp only [Fin.sum_univ_three]
  have p (a B C : Fin 3) (h : a ≠ B ∧ B ≠ C ∧ a ≠ C) (b b') := h3 a B C h.1 h.2.1 h.2.2 b b'
  fin_cases a <;> fin_cases A <;>
    simp [eps, h1, h2 0 1 (by decide), h2 0 2 (by decide), h2 1 0 (by decide), h2 1 2 (by decide), h2 2 0 (by decide), h2 2 1 (by decide),
      p 0 2 1 (by decide), p 1 0 2 (by decide), p 1 2 0 (by decide), p 2 0 1 (by decide), p 2 1 0 (by decide), s1, s2] <;> ring
theorem Nm_trace (σ : Fin 3 → ℝ) (x : Idx) : Nm σ x x = 0 := by
  have z := Nm_skew σ x.1 x.1 x.2 x.2
  obtain ⟨b, a⟩ := x
  have s2 : (q3 0 1 2 b b : ℝ) = 0 := by have := q_skew b b; have : q3 0 1 2 b b = 0 := by omega
                                         rw [this]; simp
  have h3 : ∀ B C, a ≠ B → B ≠ C → a ≠ C → (q3 a B C b b : ℝ) = 0 := fun B C h h' h'' => by rw [q_abc a B C h h' h'']; push_cast; rw [s2, mul_zero]
  unfold Nm; refine sum_eq_zero fun B _ => sum_eq_zero fun C _ => ?_
  by_cases h : a ≠ B ∧ B ≠ C ∧ a ≠ C
  · rw [show q3 (b, a).2 B C (b, a).1 (b, a).1 = q3 a B C b b from rfl, h3 B C h.1 h.2.1 h.2.2, mul_zero]
  · have : eps a B C = 0 := by unfold eps; rw [ite_eq_left (by by_contra k; push Not at k; exact h ⟨k.1, k.2.1, k.2.2⟩)]
    rw [show eps (b, a).2 B C = 0 from this]; simp

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem Dv_skew {Th : Idx → V →L[ℂ] V} (hT : Maj Th) (N : Matrix Idx Idx ℂ) (z : ∑ x, N x x = 0) (w : V) : (2 : ℂ) • Dv Th N w = Dv Th (fun x y => N x y - N y x) w := by
  have h := two_D (car_lin hT.car) N
  have h' := congrArg (fun F : Module.End ℂ V => F w) h
  simp only [LinearMap.smul_apply, LinearMap.add_apply, D_lin] at h'
  have z' : N.trace = 0 := z
  rw [z', zero_smul, add_zero] at h'
  exact h'
/-- The operator `i Σ_s T_s B_s`. -/
def CVg (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (γ : Fin 9 → Gm) (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (w : V) : V := Complex.I • ∑ s, Ty T s x (Bs γ θ x s w)

theorem Gam_lit (γ : Fin 9 → Gm) (σ : Fin 3 → ℝ) (C : Fin 3) : Gam γ (Lp σ) C = σ C • γ (sp C) := by
  unfold Gam; rw [sum_eq_single (sp C) (fun i _ h => by change (if i = sp C then σ C else 0) • _ = _; rw [ite_eq_right h, zero_smul]) (fun h => absurd (mem_univ _) h)]
  change (if sp C = sp C then σ C else 0) • _ = _; rw [ite_eq_left rfl]

theorem cv_coef {γ : Fin 9 → Gm} (hγ : ∀ i a b, γ i a b = (e1 i a b : ℝ)) (σ : Fin 3 → ℝ) (b b' : Fin 16) (a A : Fin 3) :
    ∑ s, σ a * (Real.sqrt 2 * γ (sp a) s b) * Mb γ (Lp σ) A s b' = Nm σ (b, a) (b', A) := by
  have m (s : Fin 16) : Mb γ (Lp σ) A s b' = ∑ B, ∑ C, Real.sqrt 2 / 2 * (eps A B C : ℝ) * (σ B * σ C) * ((∑ t, e1 (sp B) s t * e1 (sp C) t b' : ℤ) : ℝ) := by
    unfold Mb; rw [Matrix.sum_apply]; refine sum_congr rfl fun B _ => ?_
    rw [Matrix.sum_apply]; refine sum_congr rfl fun C _ => ?_
    rw [Gam_lit, Gam_lit, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    push_cast; simp only [hγ]; ring
  have q (B C : Fin 3) : (q3 a B C b b' : ℝ) = ∑ s, (e1 (sp a) s b : ℝ) * ((∑ t, e1 (sp B) s t * e1 (sp C) t b' : ℤ) : ℝ) := by
    unfold q3; rw [← q_mul]; push_cast; rfl
  have r : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [m, mul_sum]
  rw [sum_comm]; unfold Nm; refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun C _ => ?_
  dsimp only; rw [q, mul_sum]; refine sum_congr rfl fun s _ => ?_
  rw [hγ]; linear_combination (σ a * σ B * σ C * (eps A B C : ℝ) * (e1 (sp a) s b : ℝ) * ((∑ t, e1 (sp B) s t * e1 (sp C) t b' : ℤ) : ℝ) / 2) * r

theorem cv_diag {Th : Idx → V →L[ℂ] V} (hT : Maj Th) {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} {γ : Fin 9 → Gm} (hγ : ∀ i a b, γ i a b = (e1 i a b : ℝ)) (h : ∀ s d w, T s d w = Tg γ (fun b A => Th (b, A)) s d w)
    (σ : Fin 3 → ℝ) (w : V) : CVg T γ (fun b A => Th (b, A)) (Lp σ) w =
      (2 * (σ 0 * σ 1 * σ 2)) • (Complex.I • Dv Th G3 w) - ∑ j, (σ j * (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 - σ j ^ 2)) • KC Th (sp j, j) w := by
  have a1 : ∑ s, Ty T s (Lp σ) (Bs γ (fun b A => Th (b, A)) (Lp σ) s w) = Dv Th (fun x y => (Nm σ x y : ℂ)) w := by
    have e (s : Fin 16) : Ty T s (Lp σ) (Bs γ (fun b A => Th (b, A)) (Lp σ) s w) = ∑ x : Idx, ∑ y : Idx, (σ x.2 * (Real.sqrt 2 * γ (sp x.2) s x.1) * Mb γ (Lp σ) y.2 s y.1) • Th x (Th y w) := by
      have t : Ty T s (Lp σ) (Bs γ (fun b A => Th (b, A)) (Lp σ) s w) = ∑ a, σ a • T s (sp a, a) (Bs γ (fun b A => Th (b, A)) (Lp σ) s w) := sum_lit σ fun d => T s d _
      rw [t, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun a _ => ?_
      rw [h]; unfold Tg; dsimp only
      rw [smul_sum, smul_sum]; refine sum_congr rfl fun b _ => ?_
      unfold Bs Ls; simp only [map_sum, clm_real, smul_sum, smul_smul]
      rw [Fintype.sum_prod_type_right]
      exact sum_congr rfl fun A _ => sum_congr rfl fun b' _ => by congr 1; ring
    simp only [e]
    rw [sum_comm]; unfold Dv; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
    rw [← sum_smul, Complex.coe_smul]; congr 1
    exact cv_coef hγ σ x.1 y.1 x.2 y.2
  have a2 := Dv_skew hT (fun x y => (Nm σ x y : ℂ)) (sum_eq_zero fun x _ => by rw [Nm_trace, Complex.ofReal_zero]) w
  have a3 : Dv Th (fun x y => (Nm σ x y : ℂ) - (Nm σ y x : ℂ)) w = ((4 * (σ 0 * σ 1 * σ 2) : ℝ) : ℂ) • Dv Th G3 w - ∑ j, ((2 * (σ j * (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 - σ j ^ 2)) : ℝ) : ℂ) • Dv Th (Mk (sp j, j)) w := by
    unfold Dv; simp only [smul_sum]
    rw [sum_comm (s := univ (α := Fin 3)), ← sum_sub_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := univ (α := Fin 3)), ← sum_sub_distrib]; refine sum_congr rfl fun y _ => ?_
    simp only [smul_smul]; rw [← sum_smul, ← sub_smul]; congr 1
    have k := Nm_skew σ x.1 y.1 x.2 y.2
    have g : G3 x y = (((if x.2 = y.2 then (q3 0 1 2 x.1 y.1 : ℝ) else 0) : ℝ) : ℂ) := by unfold G3; split_ifs <;> simp
    have g' (j : Fin 3) : Mk (sp j, j) x y = (((e1 (sp j) x.1 y.1 : ℝ) * (eps j x.2 y.2 : ℝ) : ℝ) : ℂ) := by
      change (e1 (sp j) x.1 y.1 : ℂ) * (eps j x.2 y.2 : ℂ) = _; push_cast; rfl
    rw [g]; simp only [g']
    rw [← Complex.ofReal_sub, show Nm σ x y - Nm σ y x = _ from k, mul_sum]
    push_cast; congr 1; exact sum_congr rfl fun j _ => by ring
  unfold CVg; rw [a1]
  have a4 : Dv Th (fun x y => (Nm σ x y : ℂ)) w = (1 / 2 : ℂ) • ((2 : ℂ) • Dv Th (fun x y => (Nm σ x y : ℂ)) w) := by rw [smul_smul]; norm_num
  rw [a4, a2, a3, smul_sub, smul_sub, smul_sum, smul_sum]
  refine congrArg₂ _ ?_ (sum_congr rfl fun j _ => ?_)
  · rw [← Complex.coe_smul, smul_smul, smul_smul, smul_smul]; congr 1; push_cast; ring
  · rw [FCP.LowRecords.KC_Kv, Kv_eq, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]; congr 1; push_cast; ring
end Generic

#print axioms cv_diag
end
end FCP.PotOp
