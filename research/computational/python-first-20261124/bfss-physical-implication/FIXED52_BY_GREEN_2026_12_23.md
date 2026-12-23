# FIXED52-BY GREEN: native seed characterization qualified

**Run [51232966025](https://github.com/etblink/math/actions/runs/51232966025), attempt 1, GREEN** on
`e4942e4af4d32014e3aabf0b412eed84625b57c9` (main), dispatched by the owner on 2026-12-22. Verified and recorded on 2026-12-23.
[Contract](FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_CONTRACT_2026_12_22.md); previous attempt: [R1 RED](FIXED52_BY_R1_RED_RUNNER_SHUTDOWN_2026_12_22.md).

Checked in the job logs ([stored](fixed52_by_run_51232966025/)): eight shard jobs, 309 `ExactSeg` passes (39×5 + 38×3), each shard marker;
final job `158271262411` (1 h 53 min): `PREFLIGHT`, `OAI`, `RESTORE`, 35 `MODULE … PASS` lines, `replayed modules: 35 + segments 309`,
`BFSS_FIXED52_BY_FINAL_PASS`, `BFSS_FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_STRICT_PASS`. The receipt artifact was not downloaded
(host blocked from this session). The candidate files are byte-identical to `7fdca37`.

## Qualified (Q)

On the original Fock space `Fermion 2`, in `FCP.NativeSeedCharacterization`:

- `invariantSubspace_eq_span`: the common kernel of the eight star-plane generators and colour generators 1, 2 is `ℂ ∙ originalFixed52Seed`;
- `finrank_invariantSubspace`: its dimension is one;
- `groupInv_iff_mem_span`: a vector is fixed by the actual gauge action and all plane unitaries (i, 8) iff it lies on that line.

AJ, BC, BE R3 and AK are consumed inside Lean. **Not qualified:** the O5 identities, any zero-energy state of the Hamiltonian, domains,
spectrum, or physical claims. Uniqueness here is of a fermion vector, not of the BFSS ground state.

Reassessment: [RWE crosswalk assessment](../../../rwe-crosswalk-20261223/RWE_CROSSWALK_ASSESSMENT_2026_12_23.md), section "Reassessment after FIXED52-BY".
