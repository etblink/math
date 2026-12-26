import InvariantSpectrum
import FullRotations

/-! SUPPLEMENT to the review response, not qualified and not part of the candidate. It joins the candidate's own `main_theorem` to the two missing steps. Written by the reviewer against a stand-in for `diagnostics.BFSSFixed52GlobalAudit`; compiled here, unchanged except for this sentence, against the archived module of run 50520343201, with nothing assumed. -/
set_option autoImplicit false
namespace FCP.WholeSpectrum
noncomputable section
open OAI.BFSSQuantum FCP.ReducedSpectrum FCP.FullRotations FCP.BFSSP3AuxHardyG18HBD33
open FCP.BFSSSU2PhysicalDomainL6H5E8BE

local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-- The candidate's `RegularOn` and invariance are the supplement's: the same definitions. -/
theorem same_statement (E : ℝ) : RegularOn H₀ (FixedBy pairedRotationHaarProjection) E ↔ InvariantSpectrum.RegularOn H₀ (fun v => pairedRotationHaarProjection (v : FullL2 2) = v) E := Iff.rfl

/-- **The spectrum of the original Hamiltonian, restricted to the rotation-invariant physical subspace, is `[0, ∞)`**, as a set of complex numbers. -/
theorem spectrum_eq : spectrumSet Hinv = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
  spectrum_of_main_theorem fun E => (same_statement E).trans (InvariantSpectrum.main_theorem E)

/-- CONTROL. The theorem with `E ≤ 0` instead of `E < 0` is false. -/
theorem wrong_range_is_false : ¬ ∀ E : ℝ, InvariantSpectrum.RegularOn H₀ (fun v => pairedRotationHaarProjection (v : FullL2 2) = v) E ↔ E ≤ 0 := fun h =>
  lt_irrefl (0 : ℝ) ((InvariantSpectrum.main_theorem 0).mp ((h 0).mpr le_rfl))

open FCP.Channel FCP.BFSSMSYPackedCarrier FCP.BFSSFixed52 FCP.BFSSFixed52Independent in
/-- CONTROL. For the original field, any other lowest level is false. -/
theorem wrong_level_is_false {e : ℝ} (he : e ≠ e₀) : ¬ ∀ v : Fermion 2, ell (FieldPowers.Y anchorRay v) = (e : ℂ) * ell v := by
  intro h
  have h1 := (ell_field (packedCarrier literalPackedSeed)).symm.trans (h (packedCarrier literalPackedSeed))
  rw [ell_carrier, ell_packedSeed] at h1
  have h2 : ((e₀ - e : ℝ) : ℂ) * 896 = 0 := by push_cast; linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact he (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h3)).symm
  · norm_num at h3

#print axioms spectrum_eq
#print axioms wrong_range_is_false
#print axioms wrong_level_is_false
#print axioms InvariantSpectrum.main
#print axioms InvariantSpectrum.main_theorem
end
end FCP.WholeSpectrum
