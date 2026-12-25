import Invariance
import SpectrumIff

/-! LOCAL CANDIDATE, not qualified. Obligation S11: **the spectrum of the original paired SU(2) Hamiltonian on rotation-invariant states is `[0, ∞)`**.

`main`: approximate eigenvectors, gauge invariant and fixed by the rotation average, for every `E ≥ 0`.
`main_theorem`: on the rotation-invariant vectors of the domain, `H₀ - E` is bounded below and maps onto the rotation-invariant vectors if and only if `E < 0`. No hypotheses. -/
set_option autoImplicit false

namespace FCP.InvariantSpectrum
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory
open FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSNAG0 FCP.BFSSNAG2 FCP.BFSSNAG3
open FCP.BFSSP3AuxHardyG18HBD33

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian M G
local notation "avg" => pairedRotationHaarProjection

/-! ### The Hamiltonian on core functions. -/
section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A point of the square, from two points of the operator. -/
theorem square_point {A H : E →ₗ.[ℂ] E} (hAH : naturalComp A A = H) {x y z : E} (h1 : ∃ u : A.domain, (u : E) = x ∧ A u = y) (h2 : ∃ w : A.domain, (w : E) = y ∧ A w = z) : ∃ u : H.domain, (u : E) = x ∧ H u = z := by
  subst hAH
  obtain ⟨u, rfl, rfl⟩ := h1
  obtain ⟨w, hw, rfl⟩ := h2
  have hm : A u ∈ A.domain := hw ▸ w.property
  refine ⟨⟨u, ⟨⟨u, hm, rfl⟩, u.property⟩⟩, rfl, ?_⟩
  exact congrArg A (Subtype.ext hw.symm : (⟨A u, hm⟩ : A.domain) = w)

/-- The same for an operator on a subspace. -/
theorem square_sub {K : Submodule ℂ E} {A H : K →ₗ.[ℂ] K} (hAH : naturalComp A A = H) {a b c : E} (h1 : ∃ x : A.domain, ((x : K) : E) = a ∧ ((A x : K) : E) = b) (h2 : ∃ x : A.domain, ((x : K) : E) = b ∧ ((A x : K) : E) = c) :
    ∃ u : H.domain, ((u : K) : E) = a ∧ ((H u : K) : E) = c := by
  obtain ⟨x, hx, hy⟩ := h1
  obtain ⟨x', hx', hy'⟩ := h2
  obtain ⟨u, hu, hv⟩ := square_point hAH ⟨x, rfl, rfl⟩ ⟨x', Subtype.ext (hx'.trans hy.symm), rfl⟩
  exact ⟨u, (congrArg Subtype.val hu).trans hx, (congrArg Subtype.val hv).trans hy'⟩

/-- `ColorIndex 2` is `Fin 3`. -/
theorem sum_index {W : Type*} [AddCommMonoid W] (g : Fin 9 × Fin 3 → W) : ∑ p : SpaceIndex × ColorIndex 2, g p = ∑ p : Fin 9 × Fin 3, g p := rfl

/-- `H` for any second derivatives and any field. -/
theorem H_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : Boson 2 → F →L[ℝ] F} {φ : Boson 2 → F} {x : Boson 2} {d : Fin 9 × Fin 3 → F} (hd : ∀ p, d p = fderiv ℝ (fun y => fderiv ℝ φ y (LineCalc.e p)) x (LineCalc.e p)) :
    -(1 / 2 : ℝ) • (∑ p : SpaceIndex × ColorIndex 2, d p) + ValleyForm.V x • φ x + f x (φ x) = Trial.H f φ x := by
  unfold Trial.H
  rw [sum_index, PotentialCalc.V_eq x, Finset.sum_congr rfl fun p _ => hd p]
  rfl
theorem assemble {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {a a' b b' c c' : W} (h1 : a = a') (h2 : b = b') (h3 : c = c') : -(1 / 2 : ℝ) • a + b + c = -(1 / 2 : ℝ) • a' + b' + c' := by rw [h1, h2, h3]
end Abstract

theorem core_square_of {N : ℕ} (A : AlgebraData N) (B : A.GaugeData) (α : SpinIndex) (hg : (nativeCoreOperator A B α).graph = nativeCoreGraph A B α) (hc : (nativeCoreOperator A B α).closure = individualPhysicalOperator A B α)
    (hq : ∀ f : B.invariantCore, SpectrumCriterion.output B α f ∈ B.physicalSpace) {H : B.physicalSpace →ₗ.[ℂ] B.physicalSpace} (hAH : naturalComp (individualPhysicalOperator A B α) (individualPhysicalOperator A B α) = H)
    {f : SmoothCore N} (hf : f ∈ B.invariantCore) (hg' : A.charge α f ∈ B.invariantCore) :
    ∃ u : H.domain, ((u : B.physicalSpace) : FullL2 N) = coreToL2 f ∧ ((H u : B.physicalSpace) : FullL2 N) = coreToL2 (A.charge α (A.charge α f)) := by
  exact square_sub hAH (SpectrumCriterion.core_point_of A B α hg hc hq ⟨f, hf⟩) (SpectrumCriterion.core_point_of A B α hg hc hq ⟨_, hg'⟩)

/-- On the invariant core the original Hamiltonian is the square of any charge. -/
theorem core_point (α : SpinIndex) {f : SmoothCore 2} (hf : f ∈ (G).invariantCore) :
    ∃ u : (H₀).domain, ((u : (G).physicalSpace) : FullL2 2) = coreToL2 f ∧ ((H₀ u : (G).physicalSpace) : FullL2 2) = coreToL2 ((M).charge α ((M).charge α f)) := by
  have a1 := nativeCoreOperator_graph_eq M G α fun f b => FCP.BFSSICDC0.paired_core_charge_norm α b f
  have a2 := paired_native_core_closure α
  have a5 := FCP.BFSSCSQF2.paired_native_common_square α
  have a6 := FCP.SpectrumCriterion.output_physical α
  exact core_square_of M G α a1 a2 a6 a5 hf (FCP.HeavySplit.charge_invariant α hf)

/-! ### Approximate eigenvectors. -/

theorem second_derivative {N : ℕ} (f : SmoothCore N) (i : SpaceIndex) (A : ColorIndex N) (x : Boson N) :
    coordinateDerivative i A (coordinateDerivative i A f) x = fderiv ℝ (fun y => fderiv ℝ (FullSpectrum.evalN N f) y (EuclideanSpace.single (i, A) 1)) x (EuclideanSpace.single (i, A) 1) := by
  have h2 : (coordinateDerivative i A f : Boson N → Fermion N) = fun y => fderiv ℝ (FullSpectrum.evalN N f) y (EuclideanSpace.single (i, A) 1) := funext fun y => coordinateDerivative_apply _ _ _ _
  rw [coordinateDerivative_apply, h2]

/-- The Hamiltonian on a core function with the values of `φ`. -/
theorem square_value (α : SpinIndex) {f : SmoothCore 2} (hf : f ∈ (G).invariantCore) (x : Boson 2) :
    (M).charge α ((M).charge α f) x = Trial.H FieldPowers.Y (FullSpectrum.evalN 2 f) x := by
  rw [CoreHamiltonian.square_apply α hf]
  have h := H_eq (f := FieldPowers.Y) (φ := FullSpectrum.evalN 2 f) (x := x) (d := fun p => coordinateDerivative p.1 p.2 (coordinateDerivative p.1 p.2 f) x) fun p => second_derivative f p.1 p.2 x
  refine Eq.trans ?_ h
  unfold CoreHamiltonian.schrodinger
  refine assemble ?_ ?_ ?_
  · rfl
  · rfl
  · exact congrArg (fun v => FieldPowers.Y x v) (rfl : f x = FullSpectrum.evalN 2 f x)

theorem norm_of_values {N : ℕ} (f g : SmoothCore N) (c : ℂ) : ‖coreToL2 g - c • coreToL2 f‖ ^ 2 = ∫ x, ‖FullSpectrum.evalN N g x - c • FullSpectrum.evalN N f x‖ ^ 2 := by
  rw [← map_smul, ← map_sub, FullSpectrum.evalN_norm]; rfl

theorem pos_of_sq {a : ℝ} (h : 0 ≤ a) (h2 : 0 < a ^ 2) : 0 < a := lt_of_le_of_ne h fun h' => by rw [← h'] at h2; norm_num at h2

/-- `trial_ratio` with a complex scalar. -/
theorem trial_ratio_complex {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {K : Fin 3 → Fin 9 → W →L[ℂ] W} {φ : Boson 2 → W →L[ℝ] W} {s : W} {z b q : ℝ} (h : Trial.Data K φ s z b q) (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ ψ : Boson 2 → W, ψ = Trial.Φ φ s k L → 0 < ∫ x, ‖ψ x‖ ^ 2 ∧ ∀ χ : Boson 2 → W, (∀ x, χ x = Trial.H φ ψ x) → ∫ x, ‖χ x - ((k ^ 2 / 2 : ℝ) : ℂ) • ψ x‖ ^ 2 ≤ δ * ∫ x, ‖ψ x‖ ^ 2 := by
  obtain ⟨L, h1, h2, h3⟩ := Trial.trial_ratio h k hδ
  refine ⟨L, h1, fun ψ hψ => ?_⟩
  subst hψ
  refine ⟨h2, fun χ hχ => ?_⟩
  simp only [Complex.coe_smul, hχ]
  exact h3

/-- **The trial functions in the core.** Gauge invariant, fixed by the rotation average, almost an eigenvector. -/
theorem near_core (α : SpinIndex) (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ f ∈ (G).invariantCore, avg (coreToL2 f) = coreToL2 f ∧ 0 < ‖coreToL2 f‖ ∧
    ‖coreToL2 ((M).charge α ((M).charge α f)) - ((k ^ 2 / 2 : ℝ) : ℂ) • coreToL2 f‖ ^ 2 ≤ δ * ‖coreToL2 f‖ ^ 2 := by
  obtain ⟨L, hL, hr⟩ := trial_ratio_complex Invariance.original_data k hδ
  obtain ⟨f, hf⟩ := FullSpectrum.evalN_make (N := 2) (Invariance.Ψ k L) (Trial.Φ_smooth Invariance.original_data.smooth _ k hL) (Trial.Φ_support _ _ k hL)
  have hfx : ∀ x, f x = Invariance.Ψ k L x := fun x => congrFun hf x
  have hinv : f ∈ (G).invariantCore := FCP.Approximation.mem_invariantCore f fun g x => by rw [hfx, hfx, Invariance.Ψ_gauge]
  obtain ⟨hp, hr⟩ := hr (FullSpectrum.evalN 2 f) hf
  have h1 : ‖coreToL2 f‖ ^ 2 = ∫ x, ‖FullSpectrum.evalN 2 f x‖ ^ 2 := FullSpectrum.evalN_norm f
  refine ⟨f, hinv, Invariance.average_core_of_planes fun i hi t x => by rw [hfx, hfx, Invariance.Ψ_plane k L i hi t x], pos_of_sq (norm_nonneg _) (h1 ▸ hp), ?_⟩
  rw [h1, norm_of_values]
  exact hr (FullSpectrum.evalN 2 ((M).charge α ((M).charge α f))) (square_value α hinv)

/-! ### The two statements. -/
section Abstract
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem normalise {H : K →ₗ.[ℂ] K} {P : K → Prop} (hP : ∀ (c : ℂ) v, P v → P (c • v)) {E ε : ℝ} (hε : 0 < ε) {u : H.domain} (h0 : 0 < ‖(u : K)‖) (hu : P u) (h : ‖H u - (E : ℂ) • (u : K)‖ ^ 2 ≤ (ε / 2) ^ 2 * ‖(u : K)‖ ^ 2) :
    ∃ w : H.domain, ‖(w : K)‖ = 1 ∧ P w ∧ ‖H w - (E : ℂ) • (w : K)‖ < ε := by
  have h1 : ‖H u - (E : ℂ) • (u : K)‖ ≤ ε / 2 * ‖(u : K)‖ := (abs_le_of_sq_le_sq' (by rw [mul_pow]; exact h) (by positivity)).2
  have hc : ‖((‖(u : K)‖⁻¹ : ℝ) : ℂ)‖ = ‖(u : K)‖⁻¹ := by rw [Complex.norm_real, norm_inv, norm_norm]
  refine ⟨((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u, ?_, hP _ _ hu, ?_⟩
  · change ‖((‖(u : K)‖⁻¹ : ℝ) : ℂ) • (u : K)‖ = 1
    rw [norm_smul, hc, inv_mul_cancel₀ h0.ne']
  · have h4 : H (((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u) - (E : ℂ) • ((((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u : H.domain) : K) = ((‖(u : K)‖⁻¹ : ℝ) : ℂ) • (H u - (E : ℂ) • (u : K)) := by
      rw [H.map_smul, smul_sub, smul_comm]; rfl
    rw [h4, norm_smul, hc, inv_mul_lt_iff₀ h0]
    nlinarith

/-- `H - E` on the vectors with `A v = v`: bounded below, and onto these vectors. -/
def RegularOn (H : K →ₗ.[ℂ] K) (P : K → Prop) (E : ℝ) : Prop :=
  ∃ c > 0, (∀ u : H.domain, P u → c * ‖(u : K)‖ ≤ ‖H u - (E : ℂ) • (u : K)‖) ∧ ∀ y, P y → ∃ u : H.domain, P u ∧ H u - (E : ℂ) • (u : K) = y

theorem regularOn_iff {H : K →ₗ.[ℂ] K} {P : K → Prop} (h1 : ∀ E : ℝ, 0 ≤ E → ∀ ε > 0, ∃ u : H.domain, ‖(u : K)‖ = 1 ∧ P u ∧ ‖H u - (E : ℂ) • (u : K)‖ < ε)
    (h2 : ∀ E : ℝ, E < 0 → SpectrumIff.Regular H E) (h3 : ∀ (E : ℝ) (u : H.domain), P (H u - (E : ℂ) • (u : K)) → ∃ v : H.domain, P v ∧ H v - (E : ℂ) • (v : K) = H u - (E : ℂ) • (u : K)) (E : ℝ) : RegularOn H P E ↔ E < 0 := by
  constructor
  · rintro ⟨c, hc, hb, -⟩
    by_contra hE
    obtain ⟨u, a1, a2, a3⟩ := h1 E (not_lt.mp hE) c hc
    have := hb u a2
    rw [a1, mul_one] at this
    exact absurd a3 (not_lt.mpr this)
  · intro hE
    obtain ⟨c, hc, hb, hs⟩ := h2 E hE
    refine ⟨c, hc, fun u _ => hb u, fun y hy => ?_⟩
    obtain ⟨u, rfl⟩ := hs y
    exact h3 E u hy

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {N : Submodule ℂ W}

/-- Vectors of the subspace `N` fixed by `A`. -/
def FixedBy (A : W →L[ℂ] W) (v : N) : Prop := A (v : W) = v

theorem fixed_smul (A : W →L[ℂ] W) (c : ℂ) (v : N) (h : FixedBy A v) : FixedBy A (c • v) := by
  change A (c • (v : W)) = c • (v : W)
  rw [map_smul, show A (v : W) = v from h]

theorem approximate {H : N →ₗ.[ℂ] N} {A : W →L[ℂ] W} {E ε : ℝ} (hε : 0 < ε) {a b : W} (hu : ∃ u : H.domain, ((u : N) : W) = a ∧ ((H u : N) : W) = b) (h1 : A a = a) (h2 : 0 < ‖a‖) (h3 : ‖b - (E : ℂ) • a‖ ^ 2 ≤ (ε / 2) ^ 2 * ‖a‖ ^ 2) :
    ∃ u : H.domain, ‖(u : N)‖ = 1 ∧ FixedBy A (u : N) ∧ ‖H u - (E : ℂ) • (u : N)‖ < ε := by
  obtain ⟨u, rfl, rfl⟩ := hu
  exact normalise (P := FixedBy A) (fixed_smul A) hε (u := u) h2 h1 h3

/-- If `A` is idempotent and commutes with `H`, it maps solutions to solutions. -/
theorem solution {H : N →ₗ.[ℂ] N} {A : W →L[ℂ] W} (hA : ∀ v, A (A v) = A v) (hH : ∀ u : H.domain, ∃ v : H.domain, (((v : N) : W), ((H v : N) : W)) = (A ((u : N) : W), A ((H u : N) : W))) (E : ℝ) (u : H.domain)
    (h : FixedBy A (H u - (E : ℂ) • (u : N))) : ∃ v : H.domain, FixedBy A (v : N) ∧ H v - (E : ℂ) • (v : N) = H u - (E : ℂ) • (u : N) := by
  obtain ⟨v, hv⟩ := hH u
  have h1 : ((v : N) : W) = A ((u : N) : W) := congrArg Prod.fst hv
  have h2 : ((H v : N) : W) = A ((H u : N) : W) := congrArg Prod.snd hv
  refine ⟨v, ?_, Subtype.ext ?_⟩
  · change A ((v : N) : W) = _
    rw [h1, hA]
  · change ((H v : N) : W) - (E : ℂ) • ((v : N) : W) = _
    rw [h1, h2, ← map_smul, ← map_sub]
    exact h
end Abstract

/-- Fixed by the rotation average used in CLA5. -/
def Inv (v : (G).physicalSpace) : Prop := FixedBy avg v

theorem inv_iff (v : (G).physicalSpace) : Inv v ↔ avg (v : FullL2 2) = (v : FullL2 2) := Iff.rfl

/-- **M1.** For every `E ≥ 0` there are normalised rotation-invariant physical vectors in the domain with `‖H₀Ψ - EΨ‖` as small as wanted. -/
theorem main (E : ℝ) (hE : 0 ≤ E) (ε : ℝ) (hε : 0 < ε) : ∃ u : (H₀).domain, ‖(u : (G).physicalSpace)‖ = 1 ∧ Inv u ∧ ‖H₀ u - (E : ℂ) • (u : (G).physicalSpace)‖ < ε := by
  obtain ⟨f, hf, h1, h2, h3⟩ := near_core 0 (Real.sqrt (2 * E)) (δ := (ε / 2) ^ 2) (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ E two_ne_zero] at h3
  exact approximate hε (core_point 0 hf) h1 h2 h3

/-- The average commutes with `H₀ - E`. -/
theorem average_solution (E : ℝ) (u : (H₀).domain) (h : Inv (H₀ u - (E : ℂ) • (u : (G).physicalSpace))) : ∃ v : (H₀).domain, Inv v ∧ H₀ v - (E : ℂ) • (v : (G).physicalSpace) = H₀ u - (E : ℂ) • (u : (G).physicalSpace) :=
  solution pairedRotationHaarProjection_idempotent pairedRotationHaarProjection_physicalHamiltonian E u h

/-- **M2.** On rotation-invariant physical states the real spectrum of the original Hamiltonian is `[0, ∞)`. -/
theorem main_theorem (E : ℝ) : RegularOn H₀ Inv E ↔ E < 0 :=
  regularOn_iff main (fun E hE => (SpectrumIff.main_theorem E).mpr hE) average_solution E

#print axioms square_value
#print axioms core_point
#print axioms near_core
#print axioms main
#print axioms main_theorem
end
end FCP.InvariantSpectrum
