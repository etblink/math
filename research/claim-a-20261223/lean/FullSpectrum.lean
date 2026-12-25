import SpectrumCriterion
import ValleyNear
import Approximation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OP2cNonzeroOriginalGaugeVacuum
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G6QPairedSourceThetaVacuumProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG0B1NativeDetOne
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G6SOriginalGaugeVacuumIdentificationProbe

/-! LOCAL CANDIDATE, not qualified. The spectrum of the original paired SU(2) Hamiltonian is `[0, ∞)`.

`main_theorem`: for every `E ≥ 0` and `ε > 0` there is a unit vector `Ψ` in the domain of the original closed Hamiltonian with `‖H Ψ - E Ψ‖ < ε`.

This is the theorem of de Wit, Lüscher and Nicolai (1989) for this operator, by another proof. It does not say whether any `E` is an eigenvalue. -/
set_option autoImplicit false

namespace FCP.FullSpectrum
noncomputable section
open Filter Topology MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.ValleyAlgebra FCP.ValleyTrial FCP.ValleyCharge FCP.ValleyVector FCP.ValleyNear

/-- The Majorana operators with the colour index written as `Fin 3`. -/
def maj (A : AlgebraData 2) (b : Fin 16) (C : Fin 3) : Fermion 2 →L[ℂ] Fermion 2 := A.theta b C

/-- What is used of the original model. -/
structure Model (A : AlgebraData 2) (B : A.GaugeData) (vac : Fermion 2) : Prop where
  gamma : ∀ k, A.gamma k = FCP.BFSSGamma9.gamma k
  structure_eq : ∀ C D F, A.structureConstant C D F = Real.sqrt 2 * FCP.BFSSSU2.epsilon3 C D F
  kills : ∀ b C, minus (maj A) b C vac = 0
  fixed : ∀ g, B.fermion g vac = vac
  ne : vac ≠ 0
  orth : ∀ g, (Matrix.of fun C D : Fin 3 => A.adjointCoefficient g C D) * (Matrix.of fun C D : Fin 3 => A.adjointCoefficient g C D).transpose = 1
  det : ∀ g, (Matrix.of fun C D : Fin 3 => A.adjointCoefficient g C D).det = 1

section Generic
variable {A : AlgebraData 2} {B : A.GaugeData} {vac : Fermion 2}

theorem maj_car (A : AlgebraData 2) : CAR (maj A) := fun a b C D => by
  have h := A.theta_CAR a b C D
  unfold maj
  rw [h]
  by_cases hc : a = b ∧ C = D
  · rw [ite_eq_left hc, ite_eq_left hc, one_smul]
  · rw [ite_eq_right hc, ite_eq_right hc]; simp

theorem maj_symm (A : AlgebraData 2) (b : Fin 16) (C : Fin 3) (x y : Fermion 2) : inner ℂ (maj A b C x) y = inner ℂ x (maj A b C y) := (A.theta_selfAdjoint b C).isSymmetric x y

/-- The charge with every ingredient a variable, so that the colour type can be changed. -/
def chargeGen {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (θ : Fin 16 → I → (E →L[ℂ] E)) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (s : I → I → I → ℝ) (α : Fin 16) (D : Fin 9 → I → E) (x : Fin 9 → I → ℝ) (y : E) : E :=
  (∑ i : Fin 9, ∑ A : I, ∑ β : Fin 16, (-Complex.I * (γ i α β : ℂ)) • θ β A (D i A)) +
  ∑ i : Fin 9, ∑ j : Fin 9, ∑ A : I, ∑ B : I, ∑ C : I, ∑ β : Fin 16,
    ((((1 / 2 : ℝ) * s A B C * ((1 / 2 : ℝ) • (γ i * γ j - γ j * γ i)) α β : ℝ) : ℂ) * (x i B : ℂ) * (x j C : ℂ)) • θ β A y

theorem gen_apply {N : ℕ} (A : AlgebraData N) (α : SpinIndex) (f : SmoothCore N) (x : Boson N) :
    A.charge α f x = chargeGen A.theta A.gamma A.structureConstant α (fun i C => fderiv ℝ (f : Boson N → Fermion N) x (EuclideanSpace.single (i, C) 1)) (fun i C => x (i, C)) (f x) := by
  rw [A.charge_apply]
  simp only [coordinateDerivative_apply]
  rfl

theorem gen_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (θ : Fin 16 → Fin 3 → (E →L[ℂ] E)) (α : Fin 16) (D : Fin 9 → Fin 3 → E) (x : Fin 9 → Fin 3 → ℝ) (y : E) :
    chargeGen θ FCP.BFSSGamma9.gamma (fun A B C => Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C) α D x y = chargeAt θ α D x y := rfl

/-- Evaluation of test functions, for every `N`. -/
def evalN (N : ℕ) : SmoothCore N →ₗ[ℂ] (Boson N → Fermion N) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def makeN {N : ℕ} (F : Boson N → Fermion N) (h : ContDiff ℝ (⊤ : ℕ∞) F) (h1 : HasCompactSupport F) : SmoothCore N := ⟨F, h, h1, fun _ _ => trivial⟩

theorem evalN_make {N : ℕ} (F : Boson N → Fermion N) (h : ContDiff ℝ (⊤ : ℕ∞) F) (h1 : HasCompactSupport F) : ∃ f, evalN N f = F := ⟨makeN F h h1, rfl⟩
theorem evalN_norm {N : ℕ} (f : SmoothCore N) : ‖coreToL2 f‖ ^ 2 = ∫ x, ‖evalN N f x‖ ^ 2 := coreToL2_norm_sq f
theorem evalN_integrable {N : ℕ} (f : SmoothCore N) : Integrable fun x => ‖evalN N f x‖ ^ 2 := coreNormSq_integrable f

/-- The upstream charge is the finite sum of `ValleyCharge`. -/
theorem charge_eq (hm : Model A B vac) (α : Fin 16) (f : SmoothCore 2) (x : P) :
    evalN 2 (A.charge α f) x = chargeAt (maj A) α (fun i C => fderiv ℝ (evalN 2 f) x (EuclideanSpace.single (i, C) 1)) (co x) (evalN 2 f x) := by
  have h1 : A.gamma = FCP.BFSSGamma9.gamma := funext hm.gamma
  have h2 : A.structureConstant = fun C D F => Real.sqrt 2 * FCP.BFSSSU2.epsilon3 C D F := by funext C D F; exact hm.structure_eq C D F
  have h3 := gen_apply A α f x
  rw [h1, h2] at h3
  exact h3.trans (gen_three (maj A) α _ (co x) _)

theorem setting (hm : Model A B vac) (α : Fin 16) : Setting (T := SmoothCore 2) (W := FullL2 2) (maj A) vac α (evalN 2) coreToL2 (A.charge α) where
  car := maj_car A
  symm := maj_symm A
  kills := hm.kills
  ne := hm.ne
  make := fun F => evalN_make (N := 2) F
  norm := evalN_norm
  integrable := evalN_integrable
  charge := charge_eq hm α

/-- The trial functions are gauge covariant. -/
theorem covariant (hm : Model A B vac) (g : GaugeGroup 2) (k : ℝ) {n : ℝ} (σ : ℝ) (a : Fin 16) (x : Boson 2) :
    trial n k (prof (maj A) vac a σ) (B.boson g x) = B.fermion g (trial n k (prof (maj A) vac a σ) x) := by
  let U : Fermion 2 →L[ℂ] Fermion 2 := (B.fermion g).toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ∀ b C, U * maj A b C = ∑ D, ((Matrix.of fun C D : Fin 3 => A.adjointCoefficient g C D) C D : ℂ) • (maj A b D * U) := fun b C => by
    ext1 y
    rw [sum_apply]
    exact B.fermion_adjoint g b C y
  have hy : ∀ i, co (B.boson g x) i = turn (Matrix.of fun C D : Fin 3 => A.adjointCoefficient g C D) (co x i) := fun i => by
    funext D
    have h1 := congrArg (fun v : ColorVector 2 => v D) (B.spatialColor_boson g x i)
    exact h1.trans (A.colorConjugate_coefficient g _ D)
  exact trial_cov (U := U) (hm.orth g) (hm.det g) (fun u => prof_cov hU (hm.orth g) (hm.det g) (hm.fixed g) a σ u) hy n k

end Generic

/-! ### The original model -/
section Original
open FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSSU2PhysicalDomainL6G6P FCP.BFSSSU2PhysicalDomainL6G6Q FCP.BFSSSU2PhysicalDomainL6G6S
local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

theorem kills_of {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {θ : Fin 16 → Fin 3 → (F →L[ℂ] F)} {v : F} (e : Fin 8 × Fin 2 ≃ Fin 16) (c an : Fin 8 → Fin 3 → (F →L[ℂ] F)) (s : ℂ)
    (h0 : ∀ j A, θ (e (j, 0)) A = s • (c j A + an j A)) (h1 : ∀ j A, θ (e (j, 1)) A = s • (Complex.I • (c j A - an j A))) (hv : ∀ j A, an j A v = 0)
    (he : ∀ j, par (e (j, 0)) = e (j, 1) ∧ par (e (j, 1)) = e (j, 0) ∧ tsgn (e (j, 0)) = 1 ∧ tsgn (e (j, 1)) = -1) (b : Fin 16) (A : Fin 3) : minus θ b A v = 0 := by
  obtain ⟨⟨j, p⟩, rfl⟩ := e.surjective b
  obtain ⟨e1, e2, e3, e4⟩ := he j
  have hI := Complex.I_mul_I
  unfold minus
  fin_cases p
  · change ((1 / 2 : ℂ) • (θ (e (j, 0)) A + (Complex.I * (tsgn (e (j, 0)) : ℂ)) • θ (par (e (j, 0))) A)) v = 0
    rw [e1, e3, h0, h1]
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, hv]
    match_scalars; linear_combination (1 / 2) * s * hI
  · change ((1 / 2 : ℂ) • (θ (e (j, 1)) A + (Complex.I * (tsgn (e (j, 1)) : ℂ)) • θ (par (e (j, 1))) A)) v = 0
    rw [e2, e4, h0, h1]
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, hv]
    match_scalars; ring

theorem pair_labels : ∀ j : Fin 8, par ((finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)) (j, 0)) = (finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)) (j, 1) ∧ par ((finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)) (j, 1)) = (finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)) (j, 0) ∧
    tsgn ((finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)) (j, 0)) = 1 ∧ tsgn ((finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)) (j, 1)) = -1 := by decide

theorem original_kills (b : Fin 16) (C : Fin 3) : minus (maj M) b C FCP.BFSSSU2GaugeG4B.fermionVacuum = 0 :=
  kills_of (finProdFinEquiv : (Fin 8 × Fin 2) ≃ Fin (8 * 2)) (fun j A => FCP.BFSSFermionF1.creator (FCP.BFSSSU2GaugeG1A.colorModeEquiv (j, A))) (fun j A => FCP.BFSSFermionF1.annihilator (FCP.BFSSSU2GaugeG1A.colorModeEquiv (j, A))) _
    (fun j A => sourcePairedTheta_even j A) (fun j A => sourcePairedTheta_odd j A) (fun j A => by
      rw [← source24ModeVacuum_eq_actualGaugeVacuum]; exact source24ModeVacuum_annihilator _) pair_labels b C

theorem original_orth (g : GaugeGroup 2) : (Matrix.of fun C D : Fin 3 => (M).adjointCoefficient g C D) * (Matrix.of fun C D : Fin 3 => (M).adjointCoefficient g C D).transpose = 1 := by
  ext C D
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact FCP.BFSSSU2GaugeG3A.adjointCoefficient_orthogonal g C D

theorem original_det (g : GaugeGroup 2) : (Matrix.of fun C D : Fin 3 => (M).adjointCoefficient g C D).det = 1 := by
  rw [← Matrix.det_transpose]
  exact FCP.BFSSIBIG0B1NativeDetOne.originalAdjointColorMatrix_det_one g

theorem original_model : Model M G FCP.BFSSSU2GaugeG4B.fermionVacuum where
  gamma _ := rfl
  structure_eq := FCP.FrozenSource.paired_structureConstant
  kills := original_kills
  fixed := FCP.BFSSOriginalGaugeVacuumOP2C.originalFermionVacuum_fixed
  ne := FCP.BFSSOriginalGaugeVacuumOP2C.originalFermionVacuum_ne_zero
  orth := original_orth
  det := original_det

/-- Approximate eigenvectors of the charge `Q_α` for `k`, among gauge-invariant smooth functions of compact support. -/
def NearCore (α : Fin 16) (k : ℝ) : Prop := ∀ δ > 0, ∃ f ∈ (G).invariantCore, coreToL2 f ≠ 0 ∧ ‖coreToL2 ((M).charge α f) - (k : ℂ) • coreToL2 f‖ ≤ δ * ‖coreToL2 f‖

theorem original_near (α : Fin 16) (κ : ℝ) : ∃ τ : Bool, NearCore α (sig τ * κ) := by
  obtain ⟨τ, h⟩ := near_all (setting original_model α) κ
  refine ⟨τ, fun δ hδ => ?_⟩
  obtain ⟨f, ⟨n, k, hf⟩, h1, h2⟩ := h δ hδ
  refine ⟨f, FCP.Approximation.mem_invariantCore f fun g x => ?_, h1, h2⟩
  have h3 := covariant original_model g k (n := n) (sig τ) (cl α) x
  rw [← hf] at h3
  exact h3

/-- `H` has approximate eigenvectors for `E`: unit vectors in its domain with `‖H Ψ - E Ψ‖` as small as wanted. -/
def Reached (E : ℝ) : Prop := ∀ ε > 0, ∃ Ψ : (originalMinimalPhysicalNormalizedHamiltonian M G).domain, ‖(Ψ : (G).physicalSpace)‖ = 1 ∧
  ‖originalMinimalPhysicalNormalizedHamiltonian M G Ψ - (E : ℂ) • (Ψ : (G).physicalSpace)‖ < ε

theorem reached_sq (α : Fin 16) (k : ℝ) (h : NearCore α k) : Reached (k ^ 2) :=
  fun _ hε => FCP.SpectrumCriterion.hamiltonian_criterion α k h hε

theorem reached_of (P : ℝ → Prop) (h : ∀ k : ℝ, (∃ τ : Bool, P (sig τ * k))) (h1 : ∀ k, P k → Reached (k ^ 2)) (E : ℝ) (hE : 0 ≤ E) : Reached E := by
  obtain ⟨τ, h3⟩ := h (Real.sqrt E)
  have h2 : (sig τ * Real.sqrt E) ^ 2 = E := by rw [mul_pow, Real.sq_sqrt hE, pow_two, sig_sq, one_mul]
  exact h2 ▸ h1 _ h3

/-- **Every `E ≥ 0` is in the spectrum of the original paired SU(2) Hamiltonian.** -/
theorem main_theorem (E : ℝ) (hE : 0 ≤ E) : Reached E :=
  reached_of (NearCore 0) (original_near 0) (reached_sq 0) E hE
end Original

#print axioms original_near
#print axioms main_theorem
end
end FCP.FullSpectrum
