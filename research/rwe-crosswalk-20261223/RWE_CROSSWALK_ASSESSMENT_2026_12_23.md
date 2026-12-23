# RWE findings against the mathematics programme

> **Update, later on 2026-12-23.** RWEX1 is GREEN ([record](RWEX1_GREEN_2026_12_23.md)): results marked L through that gate are now Q.
> The sector question continues in the [colour-cell assessment](../colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md).

2026-12-23, Mathematics Project Lead. Labels: **Q** qualified in CI, **L** local strict Lean with replay, **A** analytical,
**C** computation, **H** hypothesis.

## Outcome

1. The classical rotational inequality is correct and sharp. It is proved in Lean for the original potential (L), by a shorter
   argument than either report's.
2. Its combination λ₂ + λ₃ is also the right quantum label. It improves our own sector theorem from λ₂ > 17 to **λ₂ + λ₃ ≥ 8** (A) and
   turns the published list of scattering types into one condition, λ₂ + λ₃ ≤ 2.
3. The anticommutators the RWE record lists as missing follow in a few lines from a theorem we qualified in November (L).
4. Rotational protection and Hopf persistence are complementary, not the same. The Hopf channel lies wholly in unprotected types.

## Sources

| Source | Pin |
|---|---|
| RWE `main` | `6c49c76c5c41f4434cc501f887c9488b679ef2b6` |
| RWE `research/native-carrier-matrix-world` | `1ce3572973734b9352f80fa1ffe26005195c3071` |
| consolidation record | blob `0cc175a086370f0519a9c368ba3b612c0da726fe` |
| Gemini PDF | blob `1cf9bb1b…`, SHA-256 `f66cbda3…c0c8aa931`, recomputed here |
| mathematics | `e4942e4af4d32014e3aabf0b412eed84625b57c9`, the pin the RWE records also use |

Read: the consolidation, its three parent records, both Lead dispositions, and Gemini's report (extracted text; many formulas
are images and were not all inspected). The two November papers were read through a page-extraction tool, not in full.
RWE programs were not rerun.

## Finding by finding

| RWE finding | Verdict | Relation to our work |
|---|---|---|
| `E ≥ √2 r (λ₂ + λ₃)` | **correct (L)**. Not in our records before | new to this programme; no prior source found in a short search |
| λ₄ = 0; √2 sharp | **correct (L)** | Gemini's additions |
| two proofs | both sound as sketched; a third is used in Lean | no singular-value decomposition or eigenvalue interlacing needed; holds for `r = |xn|` in every colour direction |
| ordinary ↔ in-plane mode | **correct (L)**, and strengthened: Wronskians scale by the constant `1 + v²/b⁴` | explains why both modes create the same quanta |
| static cancellation | algebra correct for every p (C). In flat measure the ledger is 0 for every p; in `r² dr` it is `p(p − 2)/8`, exactly the measure change | extends HPC-P2A (p = 8), which is A. The entries themselves stay A |
| product states miss −16/r² | consistent with HPC-P2A's −16 | supports treating mean-field capture as no evidence |
| `S ⊗ R`, scattering only for `R = [ℓ]`, ℓ even | published (arXiv:2611.14512, 2611.17325). The swap sign is HPC-P2B's (A) | now one condition, see below |
| zero-spin protected states | consistent with the multiplet form | transported from a high-spin partner; not an exception to rotation |
| bound states as low as E ≈ 6.53 | reported numerics, not verified here | outside our proved range |
| confinement by symmetry, "exact" | **channel statement only** | the global form bound is ours, for λ₂ + λ₃ ≥ 8 (A) |
| finite-path impulse, 2-matrix world, response runs | not checked here | no bearing on our gates |

## What our qualified results already settle

- **Mixed anticommutators.** RWE lists `{Q_a, Q_b}` for `a ≠ b` as missing. CSQ-E0b0 (Q) proves `Q_w² = Q_z²` for spinors of equal norm on
  the physical core. Taking `w = e_a + e_b`, `z = e_a − e_b` gives `{Q_a, Q_b} = 0` there (L). Still missing for `S ⊗ R`: the passage to
  eigenvectors of the closed operator, and the Spin(9) action on `S`.
- **Rotation action on fermions.** LB1C1 and W0C2B3 (Q) give an honest infinitesimal action with covariance.
- **A source singlet.** The November frontier decision listed it as undischarged. FIXED52-BY (Q) supplies it and shows it is unique in its class.

## Gaps and improvements exposed in our own work

- The confinement threshold was needlessly weak in three separate ways ([proof](SECTOR_BOUND_LAMBDA2_PLUS_LAMBDA3_2026_12_23.md)). RWE's open question
  "what is the smallest λ₂, between 2 and 17?" becomes: which of **58** transverse types with 3 ≤ λ₂ + λ₃ ≤ 7 confine?
- Those 58 include `R = 84` and `R = 128`, where the reported bound states sit. That is now the most valuable open case.
- P3_84 (12 November) had the multiplet idea and was left at "exploratory". It should have been connected to the D audit.

## Hopf persistence

HPC-P2B's slow channel is `L²(ℝ⁹) ⊗ 256` with a parity condition. All its rotation types have λ₂ + λ₃ ≤ 2 (the parity condition then removes some first weights). So:

- the asymptotic states that carry the persistent Hopf readout have no component in any type with λ₂ + λ₃ ≥ 3 (A, at the level of
  the channel);
- in a protected sector there is no escaping channel, hence nothing for that persistence theorem to act on.

Hopf persistence is transport of a marked readout by states that **do** separate. Protection is the absence of separation. Neither
implies the other, and representation-theoretic protection is not evidence for the Hopf conjecture.

## Reassessment after FIXED52-BY

BY is GREEN ([record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BY_GREEN_2026_12_23.md)), so the reassessment you asked for is due.

- **O5 identities:** no simplification. They are pointwise in the bosons, where the full symmetry is absent. Native O5 stays deferred.
- **Independence from the frozen table:** any construction of the singlet may now be used, up to one scale.
- **Sector theorem:** a real gain. The seed gives explicit nonzero states in the confined sectors `(2k, 2k, 0, 0)`, `k ≥ 4`.
- **Zero-energy existence:** unaffected.

## Negative knowledge kept

- RWE's failed predictions (C1, V3, R1, R2, T4, W2, W3, W6, S2), the undetermined P4 and the truncated mean-field reading stay as recorded there.
- Gemini's list omits the swap and the multiplet. Its minimum gap of one quantum is not sharp.
- Gemini's rounding trap: computing `V` from a Gram-matrix subtraction gives false violations at large aspect ratio.
- `t ≤ 2E|xn|` (numerical) would not lower the threshold below 8. This averaging method stops there.
- Lean: unifying `SourceEnd` with bare linear maps on the smooth core exhausts the kernel. Prove for abstract maps, then instantiate.

## Next, in order

1. Dispatch RWEX1 ([contract](RWEX1_CONTRACT_2026_12_23.md)).
2. Independent review of the sector bound. It is short, and it changes a threshold used by both projects.
3. The case `N = 3, 4`: a near-valley estimate for `R = 128` and `R = 84`.
4. `S ⊗ R` on eigenvectors, from the core anticommutators and CSQ-F2.

Not recommended now: a Lean version of the sector theorem (branching and slices have no donors), or the static ledger.
