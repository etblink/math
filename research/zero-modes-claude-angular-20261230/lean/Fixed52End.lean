import O5Angular
import ConsumerNTV
import MixedRecords
import BFSSFixed52LiteralBoundary

/-! LOCAL CANDIDATE, not qualified. The original consumer `fixed52_conditional_nonzero_kernel` with its seven families of premises supplied, `N = 1`.

This composes local candidates with a consumer whose own premises were the seven families. It is a statement about the operator that the consumer names, on
the space that the consumer names. Nothing is evaluated here, and no other property of the operator is claimed. -/

namespace FCP.Fixed52End

/-- **Composition.** The conclusion of the consumer, without hypotheses. -/
theorem fixed52_nonzero_kernel :
    ∃ k : (FCP.BFSSSU2PhysicalDomainL6H5E8BE.originalMinimalPhysicalNormalizedHamiltonian FCP.BFSSSU2GaugeG1A.pairedAlgebraData
        FCP.BFSSSU2GaugeG4J.pairedGaugeData).domain,
      FCP.BFSSSU2PhysicalDomainL6H5E8BE.originalMinimalPhysicalNormalizedHamiltonian FCP.BFSSSU2GaugeG1A.pairedAlgebraData
          FCP.BFSSSU2GaugeG4J.pairedGaugeData k = 0 ∧
        (k : FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace) ≠ 0 :=
  FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_nonzero_kernel 1
    (fun _ hl _ hr x => FCP.MixedRecords.O5_mass_all hl hr x)
    (fun _ hl _ hr x => FCP.MixedRecords.O5_y_all hl hr x)
    (fun _ hl _ hr x => FCP.O5Angular.O5_tau_all hl hr x)
    (fun _ hl _ hr x j k => FCP.DirTables.O5_nu_all hl hr x j k)
    (fun _ hl _ hr x j k => FCP.DirTables.O5_t_all hl hr x j k)
    (fun _ hl _ hr x => FCP.O5Angular.O5_beta_all hl hr x)
    (fun _ hl _ hr x => FCP.DirTables.O5_v_all hl hr x)

#print axioms fixed52_nonzero_kernel
end FCP.Fixed52End
