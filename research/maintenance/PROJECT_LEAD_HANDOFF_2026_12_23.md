# Project Lead handoff, from December 23, 2026

Continues the [December 19 handoff](PROJECT_LEAD_HANDOFF_2026_12_19.md) (sections 1 to 56, now closed). Position on one page: [current state](../CURRENT_STATE.md).

## 1. Housekeeping audit accepted (2026-12-23, late)

- Audit branch merged; [assessment](HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md) with checks, answers and decisions.
- **For Claim A:** the sharp rank-two fermion constant is dropped; constants are uniform in the type (A). **New L:** cut-offs in `xᵀx` commute with the generators and keep the cut pieces in the class of `direction_bound` (`AngularCutoff`), so no type projection is needed.
- **Next:** `T ≥ T_n`, `V ≥ V_n` and Fubini for one colour vector. Donors `slice_kinetic_le`, `potential_ge`. Then the cells and the outer region.
- **Custody:** the owner saved and verified all 222 listed ZIPs on December 23 ([record](HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md), section 4). Still only at GitHub: 39 larger ZIPs (6.8 GB, FIXED52-AJ to BU), first expiry January 9; `download_zips.py --large`.
- **Axiom reports of FIXED52-BV, BW, BX, BY and W0C2B3 read:** 559 raw reports, standard axioms only; all compiled hashes equal the local runs. ZIPs stored; each record has an addendum. No status changed.
- **New habits:** run `network.mjs find` before deriving; replace the current-state page at session end; run `check_navigation.py` before pushing; new qualifiers print axiom reports to the job log.
- No gate prepared or awaiting dispatch. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 2. The estimate inside a colour cone (2026-12-24)

- **New L** ([route note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md), [receipt](../claim-a-20261223/lean/LOCAL_RECEIPT_VALLEY_2026_12_24.json)): `valley_bound` and `cell_bound`, for the original charge form `coreForm`. In a cone `|y| ≤ η|u|` around one colour vector, `q(f) ≥ (√2 (N − 2) − Kη) ∫ |u| |f|²`. Modules `ValleyChart`, `ValleyForm`, `ValleyBound`, `CellBound`.
- **Donors reused after a search:** `massless_coreForm_energy` (42325087575), `potential_ge` and `source_potential` (RWEX1), upstream `deformedFermionField_inner_lower`.
- **Claim A itself is still A.** Left: the outer region, the partition into cones, highest-weight vectors for a given type. **Next:** the outer region.
- **Build notes.** Terms with the original fermion field can exhaust the kernel's memory: a bare `.re` makes it evaluate the field on a space of dimension `2^24`. Use a named function for the real part, state inner-product facts for a general index type, and avoid `generalize` on `‖·‖ ^ 2`.
  Run Lean with `-M 9000`; an unlimited run was killed for lack of memory.
- No gate prepared or awaiting dispatch. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 3. Custody, second round (2026-12-24)

- The owner saved all 39 large archives and the CSQF2 ZIP: 262 ZIPs in his folder.
- **Gap found:** runs of November 24 to 26, and failed runs, were on no list. 37 ZIPs existed nowhere else and begin to expire **December 24, 8:22 pm Pacific**. `download_zips.py --remaining` saves them and 400 later small ones. Details: [assessment, section 4](HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md).
- Job logs of 135 runs without a log in Git are stored in `housekeeping-20261223/job-logs/UNMATCHED_RUN_LOGS.tar.xz`.
