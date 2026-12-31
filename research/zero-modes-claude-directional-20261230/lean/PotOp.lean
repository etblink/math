import WardDiag

/-! LOCAL CANDIDATE, not qualified. The potential correction `CVn` in general form.

`Bs s x w = Σ (√2/2) ε_ABC (Γ_B Γ_C)_(sb) θ_b^A w` with `Γ_C(x) = Σ_i x_iC γ^i` is the potential operator (`pot_eq`). **`pot_turn`**: the form
`Σ_s Re i⟪T_s(x) p, B_s(x) w⟫` is unchanged under orthogonal changes of spin and under half turns of the colours. **`cv_diag`**: at a diagonal
point `i Σ_s T_s B_s = 2 σ₀σ₁σ₂ X(γ⁸γ⁷γ⁰ ⊗ 1) - Σ_j σ_j (|σ|² - σ_j²) K_j`. -/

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

local notation "Eb" => EuclideanSpace ℝ (Fin 9 × Fin 3)
abbrev Gm := Matrix (Fin 16) (Fin 16) ℝ
def Gam (γ : Fin 9 → Gm) (x : Eb) (C : Fin 3) : Gm := ∑ i, x (i, C) • γ i
/-- The coefficients of the potential operator. -/
def Mb (γ : Fin 9 → Gm) (x : Eb) (A : Fin 3) : Gm := ∑ B, ∑ C, (Real.sqrt 2 / 2 * (eps A B C : ℝ)) • (Gam γ x B * Gam γ x C)

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- A combination of the Majoranas. -/
def Ls (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (M : Fin 3 → Gm) (s : Fin 16) (w : V) : V := ∑ A, ∑ b, M A s b • θ b A w
def Bs (γ : Fin 9 → Gm) (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (x : Eb) (s : Fin 16) (w : V) : V := Ls θ (Mb γ x) s w

theorem Gam_turn {γ : Fin 9 → Gm} {O : Gm} {S : Matrix (Fin 9) (Fin 9) ℝ} (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose)) {R : Eb → Eb} (hR : ∀ x k C, R x (k, C) = ∑ l, S l k * x (l, C)) (x : Eb) (C : Fin 3) :
    Gam γ (R x) C * O.transpose = O.transpose * Gam γ x C := by
  unfold Gam
  rw [sum_mul, mul_sum]
  have a (k : Fin 9) : R x (k, C) • γ k * O.transpose = ∑ l, x (l, C) • S l k • (γ k * O.transpose) := by
    rw [hR, Matrix.smul_mul, sum_smul]; exact sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]
  simp only [a, Matrix.mul_smul, hγ, smul_sum]
  exact sum_comm
theorem Mb_turn {γ : Fin 9 → Gm} {O : Gm} {S : Matrix (Fin 9) (Fin 9) ℝ} (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose)) {R : Eb → Eb} (hR : ∀ x k C, R x (k, C) = ∑ l, S l k * x (l, C)) (x : Eb) (A : Fin 3) :
    Mb γ (R x) A * O.transpose = O.transpose * Mb γ x A := by
  unfold Mb; simp only [sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
  rw [mul_assoc, Gam_turn hγ hR, ← mul_assoc, Gam_turn hγ hR, mul_assoc]
/-- Spin. -/
theorem Bs_row {γ : Fin 9 → Gm} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} {U : V →L[ℂ] V} {O : Gm} {S : Matrix (Fin 9) (Fin 9) ℝ} (hU : ∀ b B w, U (θ b B w) = ∑ a, O a b • θ a B (U w))
    (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose)) {R : Eb → Eb} (hR : ∀ x k C, R x (k, C) = ∑ l, S l k * x (l, C)) (x : Eb) (s : Fin 16) (w : V) :
    U (Bs γ θ (R x) s w) = ∑ r, O r s • Bs γ θ x r (U w) := by
  unfold Bs Ls
  simp only [map_sum, clm_real, hU, smul_sum, smul_smul]
  rw [sum_comm (s := univ (α := Fin 16)) (t := univ (α := Fin 3))]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]; nth_rewrite 2 [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_smul, ← sum_smul]; congr 1
  have h := congrFun (congrFun (Mb_turn hγ hR x A) s) a
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  exact h

/-- Half turns have determinant one. -/
theorem eps_turn {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (D B C : Fin 3) : ∑ A, ∑ B', ∑ C', (eps A B' C' : ℝ) * hm m A D * hm m B' B * hm m C' C = eps D B C := by
  rw [Fin.sum_univ_three] at h
  have h0 : m 0 ^ 2 = 1 - m 1 ^ 2 - m 2 ^ 2 := by linarith
  have h3 : m 0 ^ 3 = m 0 * (1 - m 1 ^ 2 - m 2 ^ 2) := by rw [← h0]; ring
  have h4 : m 0 ^ 4 = (1 - m 1 ^ 2 - m 2 ^ 2) ^ 2 := by rw [← h0]; ring
  simp only [Fin.sum_univ_three, hm]
  fin_cases D <;> fin_cases B <;> fin_cases C <;> simp [eps] <;> ring_nf <;> (try simp only [h0, h3, h4]) <;> ring
theorem Gam_col (γ : Fin 9 → Gm) {m : Fin 3 → ℝ} (x : Eb) (B : Fin 3) : Gam γ (WithLp.toLp 2 (FCP.CoreShape.ht m x.ofLp)) B = ∑ D, hm m B D • Gam γ x D := by
  unfold Gam; simp only [smul_sum, smul_smul]; rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_smul]; congr 1; exact ht_col _ _ _ _
theorem Mb_col (γ : Fin 9 → Gm) {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Eb) (D : Fin 3) : ∑ A, hm m A D • Mb γ (WithLp.toLp 2 (FCP.CoreShape.ht m x.ofLp)) A = Mb γ x D := by
  have e (A : Fin 3) : hm m A D • Mb γ (WithLp.toLp 2 (FCP.CoreShape.ht m x.ofLp)) A =
      ∑ B, ∑ C, ∑ B', ∑ C', (Real.sqrt 2 / 2 * ((eps A B' C' : ℝ) * hm m A D * hm m B' B * hm m C' C)) • (Gam γ x B * Gam γ x C) := by
    unfold Mb; simp only [Gam_col, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_sum, smul_smul]
    calc _ = ∑ B', ∑ C', ∑ B, ∑ C, (Real.sqrt 2 / 2 * ((eps A B' C' : ℝ) * hm m A D * hm m B' B * hm m C' C)) • (Gam γ x B * Gam γ x C) := by
          refine sum_congr rfl fun B' _ => sum_congr rfl fun C' _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => by congr 1; ring
      _ = _ := by
          simp only [Fin.sum_univ_three]; abel
  simp only [e]
  rw [sum_comm]; unfold Mb; refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun C _ => ?_
  simp only [← sum_smul, ← mul_sum]; rw [eps_turn h]
/-- Colour. -/
theorem Bs_col {γ : Fin 9 → Gm} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} {U : V →L[ℂ] V} {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (hU : ∀ b B w, U (θ b B w) = ∑ C, hm m B C • θ b C (U w)) (x : Eb) (s : Fin 16) (w : V) :
    U (Bs γ θ (WithLp.toLp 2 (FCP.CoreShape.ht m x.ofLp)) s w) = Bs γ θ x s (U w) := by
  unfold Bs Ls
  simp only [map_sum, clm_real, hU, smul_sum, smul_smul]
  have e (D : Fin 3) (b : Fin 16) : Mb γ x D s b = ∑ A, hm m A D * Mb γ (WithLp.toLp 2 (FCP.CoreShape.ht m x.ofLp)) A s b := by
    conv_lhs => rw [← Mb_col γ h x D, Matrix.sum_apply]
    rfl
  simp only [e, sum_smul]
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun A _ => sum_congr rfl fun D _ => by rw [mul_comm]

/-- The form. -/
def pf (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (γ : Fin 9 → Gm) (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (x : Eb) (p w : V) : ℝ := ∑ s, rp (Ty T s x p) (Complex.I • Bs γ θ x s w)
theorem pf_row {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} {γ : Fin 9 → Gm} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} (hT : ∀ s d w, T s d w = Tg γ θ s d w)
    {U : V →L[ℂ] V} (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) {O : Gm} (hO : O * O.transpose = 1) {S : Matrix (Fin 9) (Fin 9) ℝ}
    (hU : ∀ b B w, U (θ b B w) = ∑ a, O a b • θ a B (U w)) (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose))
    {R : Eb → Eb} (hR : ∀ x k C, R x (k, C) = ∑ l, S l k * x (l, C)) {p w p' w' : V} (hp : U p' = p) (hw : U w' = w) (x : Eb) : pf T γ θ (R x) p' w' = pf T γ θ x p w := by
  have o (r r' : Fin 16) : ∑ s, O r s * O r' s = if r = r' then 1 else 0 := by
    have := congrFun (congrFun hO r) r'
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have t (s) : rp (Ty T s (R x) p') (Complex.I • Bs γ θ (R x) s w') = ∑ r, ∑ r', O r s * O r' s * rp (Ty T r x p) (Complex.I • Bs γ θ x r' w) := by
    rw [← rp_unitary U iU, charge_cov hT hU hγ hR, map_smul, Bs_row hU hγ hR, hp, hw, rp_sum_l]
    refine sum_congr rfl fun r _ => ?_
    rw [rp_smul_left, smul_sum, rp_sum_r, mul_sum]
    exact sum_congr rfl fun r' _ => by rw [smul_comm, rp_smul_right]; ring
  unfold pf; simp only [t]
  rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]; simp only [← sum_mul, o, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
theorem pf_col {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} {γ : Fin 9 → Gm} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} {U : V →L[ℂ] V} (iU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1)
    (hU : ∀ b B w, U (θ b B w) = ∑ C, hm m B C • θ b C (U w)) (c : ∀ s (y : Eb) w, U (Ty T s (WithLp.toLp 2 (FCP.CoreShape.ht m y.ofLp)) w) = Ty T s y (U w)) {p w p' w' : V} (hp : U p' = p) (hw : U w' = w) (x : Eb) :
    pf T γ θ (WithLp.toLp 2 (FCP.CoreShape.ht m x.ofLp)) p' w' = pf T γ θ x p w := by
  unfold pf; refine sum_congr rfl fun s _ => ?_
  rw [← rp_unitary U iU, c, map_smul, Bs_col h hU, hp, hw]
end Generic

#print axioms pf_row
#print axioms pf_col
end
end FCP.PotOp
