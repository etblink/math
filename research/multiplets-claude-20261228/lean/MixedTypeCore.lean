import MixedType
import Onto

/-! LOCAL CANDIDATE, not qualified. Source identification of the factors of the mixed-type multiplier, gauge equivariance, and the quarter turns that give
eight trial functions of equal norm whose directions cover the sphere. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FCP.MixedType
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.CoreRotation
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
local notation "M" => pairedAlgebraData

section General
variable {N : ℕ} (D : AlgebraData N)

/-- Evaluation at a point. -/
def ev (x : Boson N) : SmoothCore N →ₗ[ℂ] Fermion N where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### `r N_b` is the principal symbol of the original charge. -/

theorem K_apply (b : SpinIndex) (f : SmoothCore N) (x : Boson N) : K D b f x = D.principalSymbol (Pi.single b 1) x (f x) := by
  change ev x (K D b f) = _
  rw [D.principalSymbol_basis_apply]
  unfold K
  rw [slashV_apply]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun s _ => ?_
  change ((D.gamma i b s : ℝ) : ℂ) • ((x (i, A) : ℝ) : ℂ) • D.theta s A (f x) = _
  rw [smul_smul, ← Complex.ofReal_mul]

/-- `{K_a, K_b} = δ_ab r²`, at every point. -/
theorem K_car (a b : SpinIndex) (f : SmoothCore N) (x : Boson N) : K D a (K D b f) x + K D b (K D a f) x = ((if a = b then ‖x‖ ^ 2 else 0 : ℝ) : ℂ) • f x := by
  rw [K_apply, K_apply, K_apply, K_apply]
  have h := congrArg (fun T : Fermion N →L[ℂ] Fermion N => T (f x)) (D.cliffordLinear_mixed (D.principalCoefficients (Pi.single a 1) x) (D.principalCoefficients (Pi.single b 1) x))
  refine Eq.trans h ?_
  change ((_ : ℝ) : ℂ) • f x = _
  congr 2
  have e : ∀ c (p : SpinIndex × ColorIndex N), D.principalCoefficients (Pi.single c 1) x p = ∑ i, D.gamma i c p.1 * x (i, p.2) := fun c p => D.principalCoefficients_basis c x p.1 p.2
  have hs : ∀ i u v, D.gamma i u v = D.gamma i v u := fun i u v => congrFun (congrFun (D.gamma_symmetric i) v) u
  have hc : ∀ i j, (∑ s, D.gamma i a s * D.gamma j b s) + ∑ s, D.gamma j a s * D.gamma i b s = if i = j then (if a = b then 2 else 0) else 0 := fun i j => by
    have := congrFun (congrFun (D.gamma_clifford i j) a) b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at this
    simp only [hs _ b _]
    refine this.trans ?_
    split_ifs with h1 h2 <;> simp [Matrix.one_apply, *]
  have h2 : 2 * ∑ p : SpinIndex × ColorIndex N, (∑ i, D.gamma i a p.1 * x (i, p.2)) * (∑ j, D.gamma j b p.1 * x (j, p.2)) = if a = b then 2 * ‖x‖ ^ 2 else 0 := by
    calc _ = ∑ A : ColorIndex N, ∑ i, ∑ j, x (i, A) * x (j, A) * ((∑ s, D.gamma i a s * D.gamma j b s) + ∑ s, D.gamma j a s * D.gamma i b s) := by
          rw [Fintype.sum_prod_type_right, two_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun A _ => ?_
          have k1 : ∑ s, (∑ i, D.gamma i a s * x (i, A)) * (∑ j, D.gamma j b s * x (j, A)) = ∑ i, ∑ j, x (i, A) * x (j, A) * ∑ s, D.gamma i a s * D.gamma j b s := by
            rw [Finset.sum_congr rfl fun s _ => Finset.sum_mul_sum .., Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
          simp only [mul_add, Finset.sum_add_distrib]
          rw [k1]; congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (x (j, A))]
      _ = _ := by
          simp only [hc, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]
          split_ifs
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          · simp
  simp only [e]
  split_ifs at h2 ⊢ <;> linarith

/-! ### Gauge equivariance at every point. -/

/-- The multiplier at one point. -/
def Φx (m : ℕ) (z w : SpaceIndex → ℂ) (x : Boson N) : Module.End ℂ (Fermion N) :=
  mixedP (V := Fermion N) (g D) (fun k (A : ColorIndex N) => ((x (k, A) : ℝ) : ℂ)) (fun b => (D.principalSymbol (Pi.single b 1) x).toLinearMap) m z w

theorem Φ_apply (m : ℕ) (z w : SpaceIndex → ℂ) (f : SmoothCore N) (x : Boson N) : Φ D m z w f x = Φx D m z w x (f x) :=
  value_law (V := SmoothCore N) (W := Fermion N) (g := g D) (X := coord (N := N)) (θ := majorana D) (R := fun b => (D.principalSymbol (Pi.single b 1) x).toLinearMap) (ev x) (fun _ _ _ => rfl) (fun b f => K_apply D b f x) m z w f

variable {D}
theorem rows_gauge (G : D.GaugeData) (h : GaugeGroup N) (x : Boson N) (i j : SpaceIndex) : ∑ A : ColorIndex N, G.boson h x (i, A) * G.boson h x (j, A) = ∑ A : ColorIndex N, x (i, A) * x (j, A) := by
  have e : ∀ y : Boson N, ∑ A : ColorIndex N, y (i, A) * y (j, A) = inner ℝ (spatialColor y i) (spatialColor y j) := fun y => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun A _ => by simp [spatialColor, mul_comm]
  rw [e, e, G.spatialColor_boson, G.spatialColor_boson]
  exact D.colorConjugate_inner _ h.prop.1 _ _

/-- **Gauge equivariance of the multiplier**, for every `N`, algebra datum and gauge datum. -/
theorem gauge_law (G : D.GaugeData) (m : ℕ) (z w : SpaceIndex → ℂ) (h : GaugeGroup N) (x : Boson N) (v : Fermion N) : Φx D m z w (G.boson h x) (G.fermion h v) = G.fermion h (Φx D m z w x v) :=
  rows_law (V := Fermion N) (G.fermion h).toLinearEquiv.toLinearMap (fun i j => by
    have := congrArg (fun r : ℝ => (r : ℂ)) (rows_gauge G h x i j)
    push_cast at this; exact this) (fun b v => G.principalSymbol_covariant h x b v) m z w v

/-- An equivariant core function stays equivariant: the hypothesis of `Approximation.mem_invariantCore`. -/
theorem Φ_equivariant (G : D.GaugeData) (m : ℕ) (z w : SpaceIndex → ℂ) {f : SmoothCore N} (hf : ∀ h x, f (G.boson h x) = G.fermion h (f x)) (h : GaugeGroup N) (x : Boson N) :
    Φ D m z w f (G.boson h x) = G.fermion h (Φ D m z w f x) := by
  rw [Φ_apply, Φ_apply, hf, gauge_law]
end General

#print axioms K_apply
#print axioms K_car
#print axioms Φ_apply
#print axioms gauge_law
#print axioms Φ_equivariant

/-! ### Quarter turns. -/

/-- The image of `u` under the quarter turn in the generator plane `(i,8)`: `e₈ ↦ e_i`, `e_i ↦ −e₈`. -/
def turned (i : Fin 9) (u : Fin 9 → ℂ) : Fin 9 → ℂ := fun l => if l = i then u 8 else if l = 8 then -u i else u l

open Matrix in
theorem quarter_entries {i : Fin 9} (hi : i ≠ 8) (u : Fin 9 → ℂ) (l : Fin 9) :
    ((NormedSpace.exp ((Real.pi / 2) • FCP.QuarterTurn.G i 8)).map Complex.ofReal).mulVec u l = if l = i then u 8 else if l = 8 then -u i else u l := by
  rw [FCP.Onto.exp_G hi, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_smul, add_zero, one_smul]
  have e : ∀ k, (((1 - (Matrix.single i i 1 + Matrix.single 8 8 1)) + FCP.QuarterTurn.G i 8 : Matrix (Fin 9) (Fin 9) ℝ) l k) =
      if l = i then (if k = 8 then 1 else 0) else if l = 8 then (if k = i then -1 else 0) else if k = l then 1 else 0 := fun k => by
    simp only [FCP.QuarterTurn.G, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : l = i
    · subst h1
      by_cases h2 : k = 8
      · subst h2; simp [hi, hi.symm]
      · by_cases h3 : l = k
        · subst h3; simp [hi, hi.symm]
        · simp [h2, h3, hi, hi.symm, Ne.symm h2]
    · by_cases h2 : l = 8
      · subst h2
        by_cases h3 : k = i
        · subst h3; simp [hi, hi.symm]
        · by_cases h4 : k = 8
          · subst h4; simp [hi, hi.symm]
          · simp [h1, h3, Ne.symm h3, Ne.symm h4, hi]
      · by_cases h3 : k = l
        · subst h3; simp [h1, h2, Ne.symm h1, Ne.symm h2]
        · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, e]
  split_ifs with h1 h2
  · simp [apply_ite Complex.ofReal]
  · simp [apply_ite Complex.ofReal]
  · simp [apply_ite Complex.ofReal]

theorem quarter (i : SpaceIndex) (hi : i ≠ 8) (u : SpaceIndex → ℂ) : (Sm i (Real.pi / 2)).mulVec u = turned i u := funext fun l => quarter_entries hi u l

/-- **The quarter turns give trial functions of the same norm**, for every core function fixed by the plane rotations. -/
theorem quarter_norm (m : ℕ) (z w : SpaceIndex → ℂ) (i : SpaceIndex) (hi : i ≠ 8) {f : SmoothCore 2} (hf : ∀ t, pairedPlaneCoreAction i t f = f) :
    ‖coreToL2 (Φ M m (turned i z) (turned i w) f)‖ = ‖coreToL2 (Φ M m z w f)‖ := by
  rw [← quarter i hi, ← quarter i hi]; exact norm_law m z w i hi _ (hf _)

/-- **Eight functions cover all directions**: the original one and the turns `i = 0, …, 6`. The sum is at least `1` for a unit vector. -/
theorem cover (n : Fin 9 → ℝ) : ‖∑ l, zv l * (n l : ℂ)‖ ^ 2 + ∑ i ∈ (Finset.univ.erase 8).erase 7, ‖∑ l, turned i zv l * (n l : ℂ)‖ ^ 2 = ∑ l, n l ^ 2 + 7 * n 7 ^ 2 := by
  have e : ∀ a b : ℝ, ‖(a : ℂ) + Complex.I * b‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.normSq_add_mul_I]
  have h0 : ∑ l, zv l * (n l : ℂ) = (n 8 : ℂ) + Complex.I * n 7 := by
    have k : ∀ l, zv l * (n l : ℂ) = (if l = 8 then (n 8 : ℂ) else 0) + if l = 7 then Complex.I * n 7 else 0 := fun l => by
      unfold zv
      by_cases h8 : l = 8
      · subst h8; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide), one_mul, add_zero]
      · by_cases h7 : l = 7
        · subst h7; rw [ite_eq_right h8, ite_eq_left rfl, ite_eq_right h8, ite_eq_left rfl, zero_add]
        · rw [ite_eq_right h8, ite_eq_right h7, ite_eq_right h8, ite_eq_right h7, zero_mul, add_zero]
    simp only [k, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : ∀ i : Fin 9, i ≠ 8 → i ≠ 7 → ∑ l, turned i zv l * (n l : ℂ) = (n i : ℂ) + Complex.I * n 7 := fun i i8 i7 => by
    have k : ∀ l, turned i zv l * (n l : ℂ) = (if l = i then (n i : ℂ) else 0) + if l = 7 then Complex.I * n 7 else 0 := fun l => by
      unfold turned zv
      by_cases hi : l = i
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right i7, one_mul, add_zero]
      · by_cases h8 : l = 8
        · subst h8; rw [ite_eq_right hi, ite_eq_left rfl, ite_eq_right i8, ite_eq_right i7, ite_eq_right hi, ite_eq_right (by decide), neg_zero, zero_mul, add_zero]
        · by_cases h7 : l = 7
          · subst h7; rw [ite_eq_right hi, ite_eq_right h8, ite_eq_right h8, ite_eq_left rfl, ite_eq_right hi, ite_eq_left rfl, zero_add]
          · rw [ite_eq_right hi, ite_eq_right h8, ite_eq_right h8, ite_eq_right h7, ite_eq_right hi, ite_eq_right h7, zero_mul, add_zero]
    simp only [k, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hm : ∀ i ∈ (Finset.univ.erase (8 : Fin 9)).erase 7, ‖∑ l, turned i zv l * (n l : ℂ)‖ ^ 2 = n i ^ 2 + n 7 ^ 2 := fun i hi => by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    rw [h1 i hi.2 hi.1, e]
  rw [h0, e, Finset.sum_congr rfl hm, Finset.sum_add_distrib, Finset.sum_const, show ((Finset.univ.erase (8 : Fin 9)).erase 7).card = 7 by decide]
  have hs : ∑ l, n l ^ 2 = n 8 ^ 2 + (n 7 ^ 2 + ∑ i ∈ (Finset.univ.erase (8 : Fin 9)).erase 7, n i ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (8 : Fin 9)), ← Finset.add_sum_erase _ _ (show (7 : Fin 9) ∈ Finset.univ.erase 8 by decide)]
  rw [hs]; simp only [nsmul_eq_mul]; push_cast; ring

#print axioms quarter
#print axioms quarter_norm
#print axioms cover
end
end FCP.MixedType
