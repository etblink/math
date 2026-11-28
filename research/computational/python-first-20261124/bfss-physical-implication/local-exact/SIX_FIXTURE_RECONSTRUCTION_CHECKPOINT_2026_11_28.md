# Six-fixture exact reconstruction checkpoint — 2026-11-28

Baseline 2ba5ba5de4f968aa4454e83f96448eab9b4fca1f. Status SURVIVED_FINITE_TESTS, with partial exact polynomial reconstruction. Frozen 52-row trial unchanged.

## New fixture replays

Use the existing pinned full_sections.py and sparse integer/limb engine unchanged. 011,012,013 each completed all 12 representative directions, with literal derivative fallback at vanishing or equal eigenvalues. 111 completed 7 directly evaluated representative directions and 5 derived from the stabilizer. In all cases static, diagonal, and aggregate canonical rational arrays match independently generated frozen-kernel reference arrays by exact Git blob identity (2336 values per fixture). See the [reference evaluator](reference_full_sections.mjs) and [reference hash table](reference_fixture_hashes_011_012_111_013.json), using frozen manifest 1737fd8df46d561530ccc7b8cd3d7f3bc223148d, cross kernels 95f5dd083eef0d6d5c582c27da91e57323002520 and jet kernels f1a0bbb2ba7b585d706e6c56e11fbfb44e167306. No archived kernel used in direct occupation calculation.

| Fixture | Local audit blob | Direct representatives | Additional structural/overlap checks |
| --- | --- | ---: | ---: |
| 011 | dadd40acff6f2f513cbe218eef4ec65ff68a85a6 | 12 | 3584 |
| 012 | 1471aa9fa537b500d6687e9e917da2c6ae9b2dc5 | 12 | 3584 |
| 111 | 2b5ba792445cec6aa4928d0cd72bea5dd86408a3 | 7 | 5408 |
| 013 | 4a50f6013ec527c462bd0395dea6cdee9053755b | 12 | 3584 |

New 9344 exact kernel comparisons, 16160 structural/overlap checks. Cumulative 14016 fixture kernel comparisons over six fixtures, including derived values explicitly marked. All 64 new mass self-dot controls passed. No individual historical raw coverage count changed.

## Equal-eigenvalue stabilizer reuse

At X=diag(1,1,1) padded by spatial zero columns, simultaneous signed permutations of the three color and active spatial axes preserve X. Choose the color signed permutation with determinant +1 and lift it to SO(9) using the identical active block and identity on null space. It maps E_ai to a signed E_{pi(a),pi(i)} (transverse i=3 unchanged); the sign cancels in tau and beta by covariance of the derivative and B2. Diagonal derivatives and t carry sign +1. Offdiagonal nu vanishes under the sign stabilizer (flip two active axes, one of which is the chosen index; for a transverse axis flip the color axis and another active axis). The existing null-space rotation multiplicity six is retained. Thus the three orbit multiplicities for full 27-coordinate tau/beta are 3,6,18. This uses prior analytical covariance, not numerical symmetry alone. Actual independent directions 00,01,02,03,10,11,13; extra orbit overlaps 02,10,11,13 provide 2848 exact comparisons. Original redundant 12-direction process deliberately stopped after 11 (exit 143); ran 13 as a distinct transverse holdout (exit 0). No false synthesized raw receipts. [Executed orbit audit](audit_equal111.py) matches Git blob d06a48c54a3af213507178a6eaa6d1c12550a43a. 111 qualifies only as symmetry-assisted fixture replay.

## Independent partial polynomial reconstruction

[Executed reconstruction engine](reconstruct_full_sections.py) Git blob 1eec582bb1af7bcc3b77febab150d8b097515358. Reads canonical occupation arrays with exact audit blob checks. For scalar family degree 2d, basis s^a u^b v_det^c, a+2b+3c=d; for tensor family degree 2d include G^j, j=0,1,2 and a+2b+3c+j=d. For sections of degrees p,q, mass/nu/beta degree p+q, tau p+q-2, Y p+q+1, CV p+q+3, t p+q+2. Tensor nu data is raw diagonal derivative pairing multiplied by X_aa, t already contracted. Use exact rational row reduction with appended identity to obtain reusable left inverse; test all overdetermined fit rows. Preserve parity zeros separately. No archived coefficient is used as a fitting input. Deficient designs cannot produce fitted coefficients. The basis relies on the already established analytical invariant/covariant polynomial premise, not interpolation alone. Both holdouts explicitly excluded from fit.

Two-fixture pilot then 4,5,6-fixture expansion. At six fit fixtures 123,001,012,011,111,013: scalar and tensor designs full rank through degree 10. 425 of 656 parity-allowed section kernels uniquely recovered, 231 still deficient; 656 parity-forbidden kernels recorded as zero, 4422 exact fit checks and 7008 parity checks. Full local reconstruction_6fit_0hold.json (254240 bytes) Git blob 26e0e676211c4cab28dcf4debcff544cf5bdc891 in supplementary archive. Recompute using python reconstruct_full_sections.py 123,001,012,011,111,013 in scratch with all six local canonical and audit inputs. No independent heldout fixture evaluated. Full design also rechecked over Q rather than just modular rank: all 20 scalar/tensor degrees 0..18 full rank for 13 planned fixtures; [exact rank receipt](full_design_exact_rank.json), blob 4345b32bd419d1f74d4e15921c0e556536b5336f. This rank check adds no raw occupation data.

## Preservation

New [011](full_audit_011.json), [012](full_audit_012.json), [111](full_audit_111.json), [013](full_audit_013.json) audits, canonical archived-reference rational arrays independently matched by hash, executed reconstruction and orbit audit code are on main. Full local raw and canonical arrays, partial reconstructed coefficients, source, and logs preserved in supplemental archive BFSS_full_section_replay_011_012_111_013_2026-11-28.zip, 95 files including manifest/readme, 562403 bytes, SHA256 55e1ead3808aca598d6b1090f59afa3b2131d7c65d6e230f5c02efcebde3853b. ZIP integrity and per-file manifest hashes checked. Archive not uploaded to GitHub; previous 123/001 archive supplies remaining local inputs. No processes remain running. No Lean or CI.

## Next

Remaining fit fixtures 112,023,113,122,134,125,114; holdouts 124,223. Reuse stabilizer at repeated eigenvalues only with explicit covariance and direct overlap controls; keep raw/derived separate. Complete reconstruction with both holdouts, use reconstructed grouped polynomials for exact Gaussian integration (not archived coefficients), and perform final analytical premise audit. Physical fidelity remains conditional; no physical existence promotion.
