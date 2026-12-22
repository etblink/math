import NativeUniqueness
import ExactLine
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedSeed
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52IntegerGather

/-! LOCAL CANDIDATE (not staged, not qualified). Native seed characterization, unconditional on the certificate.

`ExactLine.all_checks` (the kernel-checked exact certificate, 309 segments) discharges the certificate hypothesis
of `NativeUniqueness`. Results, for `Inv v` = annihilation by Lean's eight original star-plane generators and
the colour generators `1, 2` on `Fermion 2`:

* `native_invariant_pair` : any two invariant vectors are proportional;
* `native_invariant_line` : a nonzero invariant vector spans the invariant space;
* `native_seed_characterization` : if the frozen seed `packedCarrier (integerPacked seedCoefficient)` is invariant
  and nonzero, every invariant vector is a complex multiple of it. Its hypotheses are the content of the QUALIFIED
  results FIXED52-AJ (star planes; run 48645709860), BE R3 (`frozenFiber_two_generators_zero`, colour; run
  49907672429) and `frozenPacked_nonzero`; `frozenSeed` below is the same expression as
  `BFSSFixed52NativeBinding.frozenFiber`, and `originalFixed52Seed` is a positive real multiple of it.
Together: the common invariant space is exactly the line spanned by the existing seed. Existence is qualified;
the uniqueness direction here is local. No physical claim. -/
set_option autoImplicit false

namespace FCP.NativeUniquenessFinal
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSU2PhysicalDomainL6G6K FCP.BFSSFixed52
open FCP.NativeUniqueness FCP.NativeTermLink

theorem native_invariant_pair (v w : Fermion 2) (hv : Inv v) (hw : Inv w) :
    FCP.NativeGenerators.xN (packedCarrier.symm v) sR • w = FCP.NativeGenerators.xN (packedCarrier.symm w) sR • v :=
  invariant_pair FCP.ExactLine.all_checks v w hv hw

theorem native_invariant_line (w : Fermion 2) (hw : Inv w) (hw0 : w ≠ 0) (v : Fermion 2) (hv : Inv v) :
    ∃ l : ℂ, v = l • w :=
  invariant_line FCP.ExactLine.all_checks w hw hw0 v hv

/-- The frozen packed seed, as in `BFSSFixed52NativeBinding.frozenFiber`. -/
noncomputable def frozenSeed : Fermion 2 := packedCarrier (integerPacked fun t => seedCoefficient t.val)

theorem native_seed_characterization
    (hS : ∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i frozenSeed = 0)
    (hC1 : sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) frozenSeed = 0)
    (hC2 : sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) frozenSeed = 0)
    (h0 : frozenSeed ≠ 0) (v : Fermion 2) (hv : Inv v) : ∃ l : ℂ, v = l • frozenSeed :=
  native_invariant_line frozenSeed ⟨hS, hC1, hC2⟩ h0 v hv

#print axioms native_invariant_pair
#print axioms native_invariant_line
#print axioms native_seed_characterization

end FCP.NativeUniquenessFinal
