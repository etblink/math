import Invariance
import MixedTypeCore
import FieldCommutator

/-! LOCAL CANDIDATE, not qualified. **The literal multiplier `Φx` as a family `Σ p_ab S_a S_b`**, the generic theorem for such families, and the identities on the original carrier.

`final_generic` is the residual estimate for any space with these data; the multiplier and the field enter by their values on vectors only, so that nothing about operators has to be unfolded at `N = 2`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.MixedFamily
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.MixedType FCP.Homogeneous FCP.ShellResidual FCP.FieldCommutator Finset MeasureTheory
local notation "M" => pairedAlgebraData
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-! ### The literal multiplier as a family `Σ p_ab S_a S_b`. -/

/-- `x_k · x_l`. -/
def dotr (x : B) (k l : Fin 9) : ℂ := ∑ A : Fin 3, ((x (k, A) : ℝ) : ℂ) * ((x (l, A) : ℝ) : ℂ)
/-- The scalar coefficient, homogeneous of degree `2m+2`. -/
def pm (gm : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (m : ℕ) (z w : Fin 9 → ℂ) (a b : Fin 16) (x : B) : ℂ :=
  (∑ k, ∑ l, z k * z l * dotr x k l) ^ m * ∑ j, (∑ k, z k * dotr x k j) * alt3 (gm j) (gv gm z) (gv gm w) a b

theorem dotr_smooth (k l : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) fun x => dotr x k l := by
  unfold dotr
  exact ContDiff.sum fun A _ => (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : B => x (k, A))).mul (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : B => x (l, A)))

theorem dotr_scale (t : ℝ) (x : B) (k l : Fin 9) : dotr (t • x) k l = (t : ℂ) ^ 2 * dotr x k l := by
  unfold dotr
  rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; push_cast; ring

theorem pm_smooth (gm : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (m : ℕ) (z w : Fin 9 → ℂ) (a b : Fin 16) : ContDiff ℝ (⊤ : ℕ∞) (pm gm m z w a b) := by
  unfold pm
  exact ((ContDiff.sum fun k _ => ContDiff.sum fun l _ => contDiff_const.mul (dotr_smooth k l)).pow m).mul
    (ContDiff.sum fun j _ => (ContDiff.sum fun k _ => contDiff_const.mul (dotr_smooth k j)).mul contDiff_const)

theorem pm_hom (gm : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (m : ℕ) (z w : Fin 9 → ℂ) (a b : Fin 16) : Hom (2 * m + 2) (pm gm m z w a b) := fun t _ x => by
  have h1 : ∑ k, ∑ l, z k * z l * dotr (t • x) k l = (t : ℂ) ^ 2 * ∑ k, ∑ l, z k * z l * dotr x k l := by
    simp only [dotr_scale, mul_sum]; exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h2 : ∑ j, (∑ k, z k * dotr (t • x) k j) * alt3 (gm j) (gv gm z) (gv gm w) a b = (t : ℂ) ^ 2 * ∑ j, (∑ k, z k * dotr x k j) * alt3 (gm j) (gv gm z) (gv gm w) a b := by
    simp only [dotr_scale, mul_sum, sum_mul]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  unfold pm
  rw [h1, h2, ← Complex.coe_smul, smul_eq_mul]; push_cast; ring

/-- `mixedP` written as `Σ p_ab R_a R_b`, for any space. -/
theorem mixedP_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (gm : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (R : Fin 16 → Module.End ℂ V) (m : ℕ) (z w : Fin 9 → ℂ) (x : B) (v : V) :
    mixedP gm (fun k (A : Fin 3) => ((x (k, A) : ℝ) : ℂ)) R m z w v = ∑ a, ∑ b, pm gm m z w a b x • R a (R b v) := by
  unfold mixedP
  rw [mixed_scalar]
  simp only [quad, LinearMap.smul_apply, LinearMap.sum_apply, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_smul]
  unfold pm dotr
  rw [mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun j _ => by ring) rfl

/-! ### The generic theorem: residual against a lower bound by the shell mass. -/

/-- For any space with these data: on a good shell the residual of `Aφ` is at most `C/√L` times its norm, if the norm has the lower bound of S2a. -/
theorem ratio_generic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Fin 3 → Fin 9 → E →L[ℂ] E} {f A : B → E →L[ℝ] E} {s : E} {z b q N : ℝ} (h : Trial.Data K f s z b q) {d : ℕ} (hA : Family f A d N) (k : ℝ)
    {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ShellPenalty.Good j → ∀ L : ℝ, L = 2 ^ (j + 3) → ∀ ψ : B → E, (∀ x, ψ x = A x (Trial.Φ f s k L x)) → ∀ n : ℝ,
      (L ^ (d + 2)) ^ 2 * α * ShellMass.mass PhaseCalc.G (j + 3) ≤ n → ∫ x, ‖Trial.H f ψ x - ((k ^ 2 / 2 : ℝ) : ℂ) • ψ x‖ ^ 2 ≤ C / L * n := by
  obtain ⟨C, hC, bd⟩ := residual_integral h hA k
  refine ⟨C / α, div_nonneg hC hα.le, fun j hg L hL ψ hψ n hn => ?_⟩
  obtain rfl : ψ = fun x => A x (Trial.Φ f s k L x) := funext hψ
  have hL0 : 0 < L := by rw [hL]; positivity
  simp only [Complex.coe_smul]
  refine (bd j hg L hL).trans ?_
  calc _ = C / α / L * ((L ^ (d + 2)) ^ 2 * α * ShellMass.mass PhaseCalc.G (j + 3)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

theorem Aop_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : Fin 16 → Fin 16 → B → ℂ) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (θ : Fin 16 → Fin 3 → E →L[ℂ] E) (x : B) (v : E) :
    Aop p γ θ x v = ∑ a, ∑ b, p a b x • Sop γ θ a x (Sop γ θ b x v) := by
  unfold Aop
  rw [_root_.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [_root_.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [_root_.smul_apply, mul_apply_eq_comp]

/-- The same with the operators given by their values, for a map `T` known to be `mixedP`. -/
theorem mixedP_vec {V : Type*} [AddCommGroup V] [Module ℂ V] {gm : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ} {R : Fin 16 → Module.End ℂ V} {R' : Fin 16 → V → V} {m : ℕ} {z w : Fin 9 → ℂ} {x : B} {T : Module.End ℂ V}
    (hT : T = mixedP gm (fun k (A : Fin 3) => ((x (k, A) : ℝ) : ℂ)) R m z w) (hR : ∀ a v, R a v = R' a v) (v : V) : T v = ∑ a, ∑ b, pm gm m z w a b x • R' a (R' b v) := by
  rw [hT, mixedP_eq]; simp only [hR]

/-- The hypotheses on the fermions, as identities between vectors: `K` and `S` are given by their values. -/
structure Values {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Fin 3 → Fin 9 → E →L[ℂ] E) (θ : Fin 16 → Fin 3 → E →L[ℂ] E) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (S : Fin 16 → B → E → E) : Prop where
  car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0
  sym : ∀ i a b, γ i a b = γ i b a
  hγ : ∀ i a b, |γ i a b| ≤ 1
  hθ : ∀ s a v, ‖θ s a v‖ ≤ ‖v‖
  hK : ∀ a i v, K a i v = ∑ b : Fin 3, ∑ c : Fin 3, ∑ α : Fin 16, ∑ β : Fin 16, ((FCP.BFSSSU2.epsilon3 a b c : ℂ) * (γ i α β : ℂ) * Complex.I) • θ α b (θ β c v)
  hS : ∀ s x v, S s x v = ∑ i : Fin 9, ∑ A : Fin 3, ∑ c : Fin 16, ((γ i s c * x (i, A) : ℝ) : ℂ) • θ c A v

section Values
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Fin 3 → Fin 9 → E →L[ℂ] E} {θ : Fin 16 → Fin 3 → E →L[ℂ] E} {γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} {S : Fin 16 → B → E → E}

theorem Values.K_eq (V : Values K θ γ S) (a : Fin 3) (i : Fin 9) (v : E) : K a i v = Kop γ θ a i v := by
  rw [V.hK]; unfold Kop
  simp only [_root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp]

theorem Values.S_eq (V : Values K θ γ S) (s : Fin 16) (x : B) (v : E) : S s x v = Sop γ θ s x v := by
  rw [V.hS]; unfold Sop
  simp only [_root_.sum_apply, _root_.smul_apply]

theorem Values.field (V : Values K θ γ S) {f : B → E →L[ℝ] E} (hf : ∀ x v, f x v = PairLevels.μ • ∑ a, ∑ i, x (i, a) • K a i v) (x : B) (v : E) : f x v = Yop γ θ x v := by
  rw [hf]; unfold Yop
  simp only [_root_.sum_apply, _root_.smul_apply, smul_sum, ← V.K_eq]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [smul_smul, Complex.coe_smul]

/-- **The generic result.** -/
theorem final_generic {f : B → E →L[ℝ] E} {s : E} {z₁ b₁ q : ℝ} (h : Trial.Data K f s z₁ b₁ q) (V : Values K θ γ S) (gm : Fin 9 → Matrix (Fin 16) (Fin 16) ℂ) (m : ℕ) (z w : Fin 9 → ℂ)
    (k : ℝ) {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ShellPenalty.Good j → ∀ L : ℝ, L = 2 ^ (j + 3) → ∀ φ ψ : B → E, φ = Trial.Φ f s k L →
      (∀ x, ψ x = ∑ a, ∑ b, pm gm m z w a b x • S a x (S b x (φ x))) → ∀ χ : B → E, (∀ x, χ x = Trial.H f ψ x) → ∀ n : ℝ,
      (L ^ (2 * m + 4)) ^ 2 * α * ShellMass.mass PhaseCalc.G (j + 3) ≤ n → ∫ x, ‖χ x - ((k ^ 2 / 2 : ℝ) : ℂ) • ψ x‖ ^ 2 ≤ C / L * n := by
  obtain ⟨N, hA⟩ := family V.car V.sym V.hγ V.hθ (V.field h.hf) (pm_smooth gm m z w) (pm_hom gm m z w)
  obtain ⟨C, hC, hr⟩ := ratio_generic h hA k hα
  refine ⟨C, hC, fun j hg L hL φ ψ hφ hψ χ hχ n hn => ?_⟩
  subst hφ
  simp only [hχ]
  exact hr j hg L hL ψ (fun x => by rw [hψ, Areal_apply, Aop_vec]; simp only [V.S_eq]) n hn
end Values

/-! ### The original data. -/

/-- The original Majoranas. -/
def th (s : Fin 16) (a : Fin 3) : Fermion 2 →L[ℂ] Fermion 2 := (M).theta s a

theorem th_car : ∀ s t a b, th s a * th t b + th t b * th s a = if (s, a) = (t, b) then 1 else 0 := FCP.AnchorLevels.car

theorem th_norm (s : Fin 16) (a : Fin 3) (v : Fermion 2) : ‖th s a v‖ ≤ ‖v‖ := by
  have h := FCP.FieldBound.theta_norm (E := Fermion 2) (θ := th) th_car FCP.FieldBound.symm s a v
  exact (abs_le_of_sq_le_sq' (by rw [h]; linarith [sq_nonneg ‖v‖]) (norm_nonneg _)).2

theorem gamma_sym (i : Fin 9) (a b : Fin 16) : (M).gamma i a b = (M).gamma i b a := congrFun (congrFun ((M).gamma_symmetric i) b) a

theorem gamma_le (i : Fin 9) (a b : Fin 16) : |(M).gamma i a b| ≤ 1 := by
  rw [FCP.BFSSMSYPythonGammaRows.sourceGamma_entry]
  have h : ((FCP.BFSSMSYPythonGammaRows.pythonRowSign i a : ℤ) : ℝ) = 1 ∨ ((FCP.BFSSMSYPythonGammaRows.pythonRowSign i a : ℤ) : ℝ) = -1 := by
    unfold FCP.BFSSMSYPythonGammaRows.pythonRowSign
    dsimp only
    split_ifs <;> norm_num
  split_ifs
  · rcases h with h | h <;> rw [h] <;> norm_num
  · norm_num

/-- The principal symbol. -/
def Sy (s : Fin 16) (x : Boson 2) (v : Fermion 2) : Fermion 2 := (M).principalSymbol (Pi.single s 1) x v

/-- **The original fermions have these values.** -/
theorem original_values : Values (E := Fermion 2) FCP.FieldBound.KM th (M).gamma Sy where
  car := th_car
  sym := gamma_sym
  hγ := gamma_le
  hθ := th_norm
  hK := FCP.FieldPowers.K_apply
  hS s x v := (M).principalSymbol_basis_apply s x v

theorem multiplier_eq (m : ℕ) (z w : Fin 9 → ℂ) (x : Boson 2) (v : Fermion 2) : Φx M m z w x v = ∑ a, ∑ b, pm (g M) m z w a b x • Sy a x (Sy b x v) :=
  mixedP_vec (V := Fermion 2) (gm := g M) (R := fun b => ((M).principalSymbol (Pi.single b 1) x).toLinearMap) (R' := fun a v => Sy a x v) (m := m) (z := z) (w := w) (x := x) (T := Φx M m z w x) rfl (fun _ _ => rfl) v

#print axioms final_generic
#print axioms original_values
#print axioms multiplier_eq
end
end FCP.MixedFamily
