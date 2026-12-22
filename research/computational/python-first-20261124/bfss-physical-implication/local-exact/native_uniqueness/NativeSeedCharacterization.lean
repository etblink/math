import NativeUniqueness
import ExactLine
import diagnostics.BFSSFixed52GlobalAudit
import diagnostics.Fixed52ExchangeChunks.SeedKBinding
import NativeGroupForm

/-! QUALIFICATION CANDIDATE. Native seed characterization: the invariant space is exactly the seed line.

Carrier: the original fermionic Fock space `Fermion 2`, with the original `pairedAlgebraData`.

* Infinitesimal form. `invariantSubspace` is the common kernel of Lean's eight original star-plane
  generators `planeK pairedAlgebraData i` (`i ≠ 8`) and the colour generators `1, 2`
  (`sourceFiberFermionColorGenerator pairedAlgebraData`). It equals `ℂ ∙ originalFixed52Seed` and has
  dimension one (`invariantSubspace_eq_span`, `finrank_invariantSubspace`).
* Group form. A vector is fixed by every element of the actual gauge action `pairedGaugeData.fermion` and by
  every plane unitary `planeUnitary pairedAlgebraData i t` (`i ≠ 8`, `t : ℝ`) iff it lies on the same line
  (`groupInv_iff_mem_span`).

Direct consumption of qualified results (no hypotheses supplied from outside):
* AJ R2 (run 48645709860): `original_fixed52_nonzero_annihilation` (star planes, nonvanishing);
* BC (run 49668732076): `frozenFiber_two_generators_zero`; BE R3 (run 49907672429):
  `originalSeed_eq_scaled_frozen`;
* group form (`NativeGroupForm`): AK's `planeUnitary_fixed_of_annihilation`, HBD62's
  `planeUnitary_hasDerivAt_zero`, the G6Z/G7K colour flows and H5E8Y's ZYZ factorisation, as in BD;
* uniqueness: `FCP.NativeUniqueness.invariant_line` with the kernel-checked certificate `ExactLine.all_checks`.
No physical claim. -/
set_option autoImplicit false

namespace FCP.NativeSeedCharacterization
noncomputable section

open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSU2PhysicalDomainL6G6K
open FCP.BFSSFixed52Independent FCP.BFSSFixed52NativeBinding FCP.BFSSFixed52SeedKBinding
open FCP.NativeUniqueness

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- The native invariant subspace: common kernel of the eight star-plane generators and colour generators 1, 2. -/
def invariantSubspace : Submodule ℂ (Fermion 2) where
  carrier := {v | Inv v}
  zero_mem' := ⟨fun i _ => map_zero _, map_zero _, map_zero _⟩
  add_mem' := by
    rintro v w ⟨hv, hv1, hv2⟩ ⟨hw, hw1, hw2⟩
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [map_add, hv i hi, hw i hi, add_zero]
    · rw [map_add, hv1, hw1, add_zero]
    · rw [map_add, hv2, hw2, add_zero]
  smul_mem' := by
    rintro c v ⟨hv, hv1, hv2⟩
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [map_smul, hv i hi, smul_zero]
    · rw [map_smul, hv1, smul_zero]
    · rw [map_smul, hv2, smul_zero]

theorem mem_invariantSubspace (v : Fermion 2) : v ∈ invariantSubspace ↔ Inv v := Iff.rfl

/-- The existing seed is invariant: star planes from AJ, colour generators from BC (scaled). -/
theorem seed_inv : Inv originalFixed52Seed := by
  have hc := frozenFiber_two_generators_zero
  refine ⟨original_fixed52_nonzero_annihilation.2, ?_, ?_⟩
  · rw [originalSeed_eq_scaled_frozen, ← Complex.coe_smul, map_smul, hc.2, smul_zero]
  · rw [originalSeed_eq_scaled_frozen, ← Complex.coe_smul, map_smul, hc.1, smul_zero]

theorem seed_ne_zero : originalFixed52Seed ≠ 0 := original_fixed52_nonzero_annihilation.1

/-- Every invariant vector is a complex multiple of the existing seed. -/
theorem inv_iff_mem_span (v : Fermion 2) :
    Inv v ↔ v ∈ Submodule.span ℂ {originalFixed52Seed} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hv
    obtain ⟨l, hl⟩ := invariant_line FCP.ExactLine.all_checks originalFixed52Seed seed_inv seed_ne_zero v hv
    exact ⟨l, hl.symm⟩
  · rintro ⟨l, rfl⟩
    exact invariantSubspace.smul_mem l seed_inv

/-- **Native seed characterization.** The invariant subspace is exactly the line spanned by the seed. -/
theorem invariantSubspace_eq_span : invariantSubspace = Submodule.span ℂ {originalFixed52Seed} :=
  Submodule.ext inv_iff_mem_span

theorem finrank_invariantSubspace : Module.finrank ℂ invariantSubspace = 1 := by
  rw [invariantSubspace_eq_span]
  exact finrank_span_singleton seed_ne_zero

/-- The line does not depend on the normalisation: the unnormalised frozen fiber spans the same line. -/
theorem span_frozenFiber : Submodule.span ℂ {frozenFiber} = Submodule.span ℂ {originalFixed52Seed} := by
  have hr : ((1 / Real.sqrt 8072064 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  rw [originalSeed_eq_scaled_frozen, ← Complex.coe_smul, Submodule.span_singleton_smul_eq (Ne.isUnit hr)]

/-! Group form (generic equivalence in `NativeGroupForm`). -/

abbrev GroupInv := FCP.NativeGroupForm.GroupInv

theorem groupInv_iff_inv (v : Fermion 2) : GroupInv v ↔ Inv v := FCP.NativeGroupForm.groupInv_iff_lieInv v

/-- **Group form.** Fixed by the actual gauge action and by every plane unitary in the planes `(i, 8)` iff
on the seed line. -/
theorem groupInv_iff_mem_span (v : Fermion 2) :
    GroupInv v ↔ v ∈ Submodule.span ℂ {originalFixed52Seed} :=
  (groupInv_iff_inv v).trans (inv_iff_mem_span v)

#print axioms seed_inv
#print axioms inv_iff_mem_span
#print axioms invariantSubspace_eq_span
#print axioms finrank_invariantSubspace
#print axioms span_frozenFiber
#print axioms groupInv_iff_inv
#print axioms groupInv_iff_mem_span

end
end FCP.NativeSeedCharacterization
