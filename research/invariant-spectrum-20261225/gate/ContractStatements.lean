import WholeSpectrum
import ThirtySixPlanes

/-! The statements M1 to M5 of the amended contract, written out. No new mathematics: every proof is a theorem of the candidate or the supplement. If a definition of the candidate or the supplement meant something else, this file would not compile. -/
set_option autoImplicit false

namespace FCP.ContractStatements
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.ReducedSpectrum FCP.FullRotations NormedSpace
open FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator

/-- The complement of a spectrum, written out, for any operator. -/
theorem outside {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {A : K →ₗ.[ℂ] K} (h : spectrumSet A = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}) (z : ℂ) :
    (∃ B : K →L[ℂ] K, (∀ y, ∃ u : A.domain, (u : K) = B y ∧ A u - z • (u : K) = y) ∧ ∀ u : A.domain, B (A u - z • (u : K)) = u) ↔ ¬ (z.im = 0 ∧ 0 ≤ z.re) := by
  have h1 : (z ∈ spectrumSet A) ↔ (z.im = 0 ∧ 0 ≤ z.re) := by rw [h]; exact Iff.rfl
  rw [← h1]
  exact not_not.symm

/-- Gauge-invariant states. -/
local notation "P₀" => FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace
/-- The original Hamiltonian on them. -/
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "avg" => pairedRotationHaarProjection
/-- The gauge-invariant states fixed by the rotation average. -/
local notation "I₀" => fixed (onSub pairedRotationHaarProjection pairedRotationHaarProjection_mem_physical)

/-- **M1.** Approximate eigenvectors for every `E ≥ 0`. -/
theorem M1 (E : ℝ) (hE : 0 ≤ E) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : (H₀).domain, ‖(u : P₀)‖ = 1 ∧ avg ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2) ∧ ‖H₀ u - (E : ℂ) • (u : P₀)‖ < ε :=
  InvariantSpectrum.main E hE ε hε

/-- **M2.** For real `E`: bounded below and onto, on invariant vectors, if and only if `E < 0`. -/
theorem M2 (E : ℝ) :
    (∃ c > 0, (∀ u : (H₀).domain, avg ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2) → c * ‖(u : P₀)‖ ≤ ‖H₀ u - (E : ℂ) • (u : P₀)‖) ∧
      ∀ y : P₀, avg (y : FullL2 2) = (y : FullL2 2) → ∃ u : (H₀).domain, avg ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2) ∧ H₀ u - (E : ℂ) • (u : P₀) = y) ↔ E < 0 :=
  InvariantSpectrum.main_theorem E

/-- The space of M3 and M4: gauge-invariant states fixed by the average. -/
theorem mem_invariant (v : P₀) : v ∈ I₀ ↔ avg (v : FullL2 2) = (v : FullL2 2) := onSub_fixed _ _ v

/-- The operator of M3 and M4 has the whole invariant part of the domain of `H₀` … -/
theorem mem_domain (v : I₀) : v ∈ Hinv.domain ↔ ((v : P₀)) ∈ (H₀).domain := Iff.rfl

/-- … and acts there as `H₀`. -/
theorem apply (u : Hinv.domain) : ((Hinv u : I₀) : P₀) = H₀ ⟨((u : I₀) : P₀), u.2⟩ := rfl

/-- **M3.** `H₀ - z` on the invariant states has an everywhere defined bounded two-sided inverse exactly for `z` outside `[0, ∞)`. -/
theorem M3 (z : ℂ) :
    (∃ B : I₀ →L[ℂ] I₀, (∀ y, ∃ u : Hinv.domain, (u : I₀) = B y ∧ Hinv u - z • (u : I₀) = y) ∧ ∀ u : Hinv.domain, B (Hinv u - z • (u : I₀)) = u) ↔ ¬ (z.im = 0 ∧ 0 ≤ z.re) :=
  outside WholeSpectrum.spectrum_eq z

/-- **M4.** The restriction is self-adjoint. -/
theorem M4 :
    have := physical_complete
    have : CompleteSpace I₀ := (fixed_closed _).isComplete.completeSpace_coe
    IsSelfAdjoint Hinv := Hinv_selfAdjoint

/-- **M5.** Fixed by the average = fixed by the rotation in each coordinate plane, by every angle, on positions and fermions together. -/
theorem M5 (v : FullL2 2) : avg v = v ↔ ∀ i j : SpaceIndex, i ≠ j → ∀ (t : ℝ) (g : RotationAmbient),
    (g.1 : Matrix SpaceIndex SpaceIndex ℝ) = exp (t • (Matrix.single i j 1 - Matrix.single j i 1)) →
    (g.2.1 : GammaMatrix) = exp (t • pairedAlgebraData.sourceSpinPlaneGenerator i j) →
    (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) = exp ((t : ℂ) • FermionAlgebra.K i j) → pairedRotationL2 g v = v := by
  rw [ThirtySixPlanes.invariant_iff_planes]
  exact ⟨fun h i j hij t g h1 h2 h3 => h i j hij t g ⟨h1, h2, h3⟩, fun h i j hij t g hg => h i j hij t g hg.1 hg.2.1 hg.2.2⟩

#print axioms M1
#print axioms M2
#print axioms mem_invariant
#print axioms mem_domain
#print axioms apply
#print axioms M3
#print axioms M4
#print axioms M5
end
end FCP.ContractStatements
