import ApproxSpectrum
import Partners

/-! LOCAL CANDIDATE, not qualified. A criterion for the spectrum of the original Hamiltonian, on gauge-invariant smooth functions.

If for some charge `Q` and every `δ > 0` there is a nonzero gauge-invariant core function with `‖Q f − k f‖ ≤ δ ‖f‖`, then `H` has approximate eigenvectors for `k²`. -/
set_option autoImplicit false

namespace FCP.SpectrumCriterion
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSNAG0 FCP.BFSSNAG2 FCP.BFSSNAG3

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

section Abstract
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The criterion for operators on a closed subspace `K`. -/
theorem criterion {K : Submodule ℂ E} [CompleteSpace K] {A H : K →ₗ.[ℂ] K} (hA : IsSelfAdjoint A) (hH : IsSelfAdjoint H) (hAH : naturalComp A A = H) {e q : ι → E}
    (hD : ∀ f, ∃ x : A.domain, ((x : K) : E) = e f ∧ ((A x : K) : E) = q f) (k : ℝ) (h : ∀ δ > 0, ∃ f, e f ≠ 0 ∧ ‖q f - (k : ℂ) • e f‖ ≤ δ * ‖e f‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : H.domain, ‖(Ψ : K)‖ = 1 ∧ ‖H Ψ - ((k ^ 2 : ℝ) : ℂ) • (Ψ : K)‖ < ε := by
  have hs : ∀ x y : A.domain, inner ℂ (A x) (y : K) = inner ℂ (x : K) (A y) := fun x y => by
    have h1 := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h1
    exact h1 x y
  obtain ⟨u, h0, h1⟩ := FCP.ApproxSpectrum.square_approx hs hH hAH k (fun δ hδ => by
    obtain ⟨f, h2, h3⟩ := h δ hδ
    obtain ⟨x, hx, hy⟩ := hD f
    refine ⟨x, fun h4 => h2 (by rw [← hx, h4]; rfl), ?_⟩
    rw [← hx, ← hy] at h3
    exact h3) hε
  have hp : 0 < ‖(u : K)‖ := norm_pos_iff.mpr h0
  refine ⟨((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
  · change ‖((‖(u : K)‖⁻¹ : ℝ) : ℂ) • (u : K)‖ = 1
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  · have h4 : H (((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u) - ((k ^ 2 : ℝ) : ℂ) • ((((‖(u : K)‖⁻¹ : ℝ) : ℂ) • u : H.domain) : K) =
        ((‖(u : K)‖⁻¹ : ℝ) : ℂ) • (H u - ((k ^ 2 : ℝ) : ℂ) • (u : K)) := by
      rw [H.map_smul, smul_sub, smul_comm]; rfl
    rw [h4, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_lt_iff₀ hp, mul_comm]
    exact h1

/-- Points of the graph of the closure. -/
theorem closure_point {K : Submodule ℂ E} {A₀ A : K →ₗ.[ℂ] K} (hc : A₀.closure = A) {x y : K} (h : (x, y) ∈ A₀.graph) : ∃ u : A.domain, (u : K) = x ∧ A u = y := by
  subst hc
  exact (LinearPMap.mem_graph_iff _).mp (LinearPMap.le_graph_of_le (LinearPMap.le_closure A₀) h)
end Abstract

/-- A core function, and its charge, in `L²`. -/
def value {N : ℕ} {A : AlgebraData N} (B : A.GaugeData) (f : B.invariantCore) : FullL2 N := coreToL2 f.val
def output {N : ℕ} {A : AlgebraData N} (B : A.GaugeData) (α : SpinIndex) (f : B.invariantCore) : FullL2 N := coreToL2 (A.charge α f.val)

theorem value_physical {N : ℕ} {A : AlgebraData N} (B : A.GaugeData) (f : B.invariantCore) : value B f ∈ B.physicalSpace := f.property

theorem native_mem {N : ℕ} (A : AlgebraData N) (B : A.GaugeData) (α : SpinIndex) (f : B.invariantCore) (u v : B.physicalSpace) (hu : (u : FullL2 N) = value B f) (hv : (v : FullL2 N) = output B α f) :
    (u, v) ∈ nativeCoreGraph A B α := (nativeCoreGraph_mem_iff A B α u v).mpr ⟨f, hu.symm, hv.symm⟩

/-- Core functions in the domain of one closed charge, for any gauge data with equal charge norms. -/
theorem core_point_of {N : ℕ} (A : AlgebraData N) (B : A.GaugeData) (α : SpinIndex) (hg : (nativeCoreOperator A B α).graph = nativeCoreGraph A B α)
    (hc : (nativeCoreOperator A B α).closure = individualPhysicalOperator A B α) (hq : ∀ f : B.invariantCore, output B α f ∈ B.physicalSpace) (f : B.invariantCore) :
    ∃ x : (individualPhysicalOperator A B α).domain, ((x : B.physicalSpace) : FullL2 N) = value B f ∧
      ((individualPhysicalOperator A B α x : B.physicalSpace) : FullL2 N) = output B α f := by
  have h3 := native_mem A B α f ⟨_, value_physical B f⟩ ⟨_, hq f⟩ rfl rfl
  rw [← hg] at h3
  obtain ⟨u, hu, hy⟩ := closure_point hc h3
  exact ⟨u, congrArg Subtype.val hu, congrArg Subtype.val hy⟩

/-- The criterion for any gauge data with the properties proved for the original one. -/
theorem criterion_of {N : ℕ} (A : AlgebraData N) (B : A.GaugeData) (α : SpinIndex) [CompleteSpace B.physicalSpace]
    (hg : (nativeCoreOperator A B α).graph = nativeCoreGraph A B α)
    (hc : (nativeCoreOperator A B α).closure = individualPhysicalOperator A B α) (hA : IsSelfAdjoint (individualPhysicalOperator A B α)) {H : B.physicalSpace →ₗ.[ℂ] B.physicalSpace} (hH : IsSelfAdjoint H)
    (hAH : naturalComp (individualPhysicalOperator A B α) (individualPhysicalOperator A B α) = H)
    (hq : ∀ f : B.invariantCore, output B α f ∈ B.physicalSpace) (k : ℝ)
    (h : ∀ δ > 0, ∃ f ∈ B.invariantCore, coreToL2 f ≠ 0 ∧ ‖coreToL2 (A.charge α f) - (k : ℂ) • coreToL2 f‖ ≤ δ * ‖coreToL2 f‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : (H).domain, ‖(Ψ : B.physicalSpace)‖ = 1 ∧
      ‖H Ψ - ((k ^ 2 : ℝ) : ℂ) • (Ψ : B.physicalSpace)‖ < ε :=
by
  have h2 : ∀ δ > 0, ∃ f : B.invariantCore, value B f ≠ 0 ∧ ‖output B α f - (k : ℂ) • value B f‖ ≤ δ * ‖value B f‖ := fun δ hδ => by
    obtain ⟨f, hf, h1, h2⟩ := h δ hδ
    exact ⟨⟨f, hf⟩, h1, h2⟩
  exact criterion hA hH hAH (core_point_of A B α hg hc hq) k h2 hε

theorem output_physical (α : SpinIndex) (f : (G).invariantCore) : output G α f ∈ (G).physicalSpace := FCP.HeavySplit.charge_invariant α f.2

/-- **Criterion for the original Hamiltonian.** -/
theorem hamiltonian_criterion (α : SpinIndex) (k : ℝ)
    (h : ∀ δ > 0, ∃ f ∈ (G).invariantCore, coreToL2 f ≠ 0 ∧ ‖coreToL2 ((M).charge α f) - (k : ℂ) • coreToL2 f‖ ≤ δ * ‖coreToL2 f‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : (originalMinimalPhysicalNormalizedHamiltonian M G).domain, ‖(Ψ : (G).physicalSpace)‖ = 1 ∧
      ‖originalMinimalPhysicalNormalizedHamiltonian M G Ψ - ((k ^ 2 : ℝ) : ℂ) • (Ψ : (G).physicalSpace)‖ < ε := by
  let : CompleteSpace (G).physicalSpace := (G).physicalSpace_closed.isComplete.completeSpace_coe
  have a1 := nativeCoreOperator_graph_eq M G α fun f b => FCP.BFSSICDC0.paired_core_charge_norm α b f
  have a2 := paired_native_core_closure α
  have a3 := paired_native_selfAdjoint α
  have a4 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint M G
  have a5 := FCP.BFSSCSQF2.paired_native_common_square α
  have a6 := output_physical α
  exact criterion_of M G α a1 a2 a3 a4 a5 a6 k h hε

#print axioms criterion
#print axioms hamiltonian_criterion
end
end FCP.SpectrumCriterion
