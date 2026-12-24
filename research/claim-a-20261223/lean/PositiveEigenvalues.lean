import PhysicalSpectrum

/-! LOCAL CANDIDATE, not qualified. The main theorem of the manuscript "Positive eigenvalues of the relative SU(2) BFSS Hamiltonian" (family 270), for the operator
defined in the upstream Lean source: an orthonormal sequence of eigenvectors in the domain of `H`, with positive eigenvalues tending to infinity.

A separate consumer: the statement uses upstream objects only. The proof is not the manuscript's: it uses rotation types with `λ₂ + λ₃ ≥ 3`. -/
set_option autoImplicit false

namespace FCP.PositiveEigenvalues
noncomputable section
open Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2PhysicalDomainL6H5E8BE

/-- A sequence of eigenvalues tending to infinity. -/
theorem exists_sequence {P : ℝ → Prop} (h : ∀ L : ℝ, ∃ l, L < l ∧ 0 < l ∧ P l) : ∃ E : ℕ → ℝ, StrictMono E ∧ (∀ j, 0 < E j) ∧ Tendsto E atTop atTop ∧ ∀ j, P (E j) := by
  choose f h1 h2 h3 using h
  let E : ℕ → ℝ := fun n => Nat.rec (f 0) (fun n x => f (max x (n + 1))) n
  have hs : ∀ n, E (n + 1) = f (max (E n) (n + 1)) := fun n => rfl
  have hm : StrictMono E := strictMono_nat_of_lt_succ fun n => by rw [hs]; exact lt_of_le_of_lt (le_max_left _ _) (h1 _)
  have hge : ∀ n : ℕ, (n : ℝ) ≤ E n := fun n => by
    cases n with
    | zero => rw [Nat.cast_zero]; exact (h2 0).le
    | succ n => rw [hs, Nat.cast_succ]; exact ((le_max_right _ _).trans_lt (h1 _)).le
  refine ⟨E, hm, fun j => ?_, tendsto_atTop_mono hge tendsto_natCast_atTop_atTop, fun j => ?_⟩
  · cases j with
    | zero => exact h2 _
    | succ n => rw [hs]; exact h2 _
  · cases j with
    | zero => exact h3 _
    | succ n => rw [hs]; exact h3 _

/-- **Infinitely many positive eigenvalues, tending to infinity, with orthonormal eigenvectors in the domain.** -/
theorem main_theorem : ∃ (Ψ : ℕ → (originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData).domain) (E : ℕ → ℝ),
    Orthonormal ℂ (fun j => ((Ψ j : pairedGaugeData.physicalSpace) : FullL2 2)) ∧ (∀ j, 0 < E j) ∧ Tendsto E atTop atTop ∧
    ∀ j, originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData (Ψ j) = (E j : ℂ) • (Ψ j : pairedGaugeData.physicalSpace) := by
  obtain ⟨E, hm, h1, h2, h3⟩ := exists_sequence (P := fun l => ∃ u : FullL2 2, u ≠ 0 ∧ FCP.PhysicalSpectrum.IsEigen l u) FCP.PhysicalSpectrum.exists_eigenvectors
  choose u hu h using h3
  have hu' : ∀ j, u j ∈ FCP.FormSpectrum.eig (coreToL2 (N := 2)) (FCP.OriginalEigenvectors.chargeEnd pairedAlgebraData) pairedGaugeData.invariantCore (E j) :=
    fun j => (FCP.OriginalEigenvectors.eig_iff_hamiltonian pairedAlgebraData pairedGaugeData (E j) (u j)).mpr (h j)
  -- normalise
  let c : ℕ → ℂ := fun j => ((‖u j‖⁻¹ : ℝ) : ℂ)
  have hv : ∀ j, c j • u j ∈ FCP.FormSpectrum.eig (coreToL2 (N := 2)) (FCP.OriginalEigenvectors.chargeEnd pairedAlgebraData) pairedGaugeData.invariantCore (E j) :=
    fun j => Submodule.smul_mem _ _ (hu' j)
  choose Ψ e1 e2 using fun j => (FCP.OriginalEigenvectors.eig_iff_hamiltonian pairedAlgebraData pairedGaugeData (E j) (c j • u j)).mp (hv j)
  refine ⟨Ψ, E, ⟨fun j => ?_, fun j k hjk => ?_⟩, h1, h2, e2⟩
  · change ‖((Ψ j : pairedGaugeData.physicalSpace) : FullL2 2)‖ = 1
    rw [e1, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu j))]
  · change inner ℂ ((Ψ j : pairedGaugeData.physicalSpace) : FullL2 2) ((Ψ k : pairedGaugeData.physicalSpace) : FullL2 2) = 0
    rw [e1, e1]
    exact FCP.FormSpectrum.eig_orthogonal (hm.injective.ne hjk) (hv j) (hv k)

#print axioms main_theorem
end
end FCP.PositiveEigenvalues
