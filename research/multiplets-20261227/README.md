# Multiplets

Started 2026-12-27, after [SEC1](../rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md).

1. [Obligation](PROOF_OBLIGATION.md), then the [result](RESULT_2026_12_27.md): the discrete part of CLA7 with the odd sectors added, one gap for all odd sectors, growth of their energies. **L.**
2. [Assessment](reviews/ASSESSMENT_ASSISTANT_ODD_COUNTING_2026_12_27.md) of the Mathematics Assistant's notes on odd-sector counting, with the angular multiplicities.
3. [Grok's reading, assessed](reviews/ASSESSMENT_GROK_MULTIPLETS_2026_12_28.md); after it, the [complete argument for the multiplet labels](MULTIPLET_LABELS_2026_12_28.md) (**A**) and the [statement file](lean/PartStatements.lean).
   [Second reading, assessed](reviews/ASSESSMENT_GROK_DPO1_2026_12_28.md): the statements stand, the argument for the labels was completed.
4. **[DPO1 GREEN](DPO1_GREEN_2026_12_28.md): the authoritative record (Q).** [Contract](DPO1_CONTRACT_2026_12_28.md) ([proposal](CONTRACT_PROPOSAL_DPO1_2026_12_28.md)).
   Separate from it: [one rotation type for each positive even label](reviews/ASSESSMENT_ASSISTANT_ISOLATION_2026_12_28.md), a proof of the Mathematics Assistant (**A**). The open spectral question: [obligation for the even labels](PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md); **[proof](EVEN_LABELS_PROOF_2026_12_28.md) (A)**, [read and corrected](reviews/ASSESSMENT_EVEN_LABELS_2026_12_28.md), [numerical test](experiments/README.md), [plan for Lean](FORMALIZATION_PLAN_EVEN_LABELS_2026_12_28.md).
5. [Exact checks](checks/representation_checks.py) of the tensor products and multiplicities, and of the [types that isolate one even label](checks/isolating_types.py); [replay and controls](tools/replay_and_controls_2.py) (paths of the working container).

Lean files compile in the order `SpinSplit`, `ExtendedPart`, `AngularGrowth`, `PartSpectrum`, `PartStatements`.
