# FIXED52: native seed characterization (2026-12-22)

> **Update, same day:** the open obligations of §5–§6 are discharged by a different, exact route; see
> [FIXED52_NATIVE_SEED_UNIQUENESS_LOCAL_2026_12_22.md](FIXED52_NATIVE_SEED_UNIQUENESS_LOCAL_2026_12_22.md). This record is
> kept unchanged below as the F_p stage.

December 22, 2026 Pacific. Owner request of 2026-12-21 23:05, items A–C. Evidence labels: **Q** CI-qualified, **L** local strict Lean replay or strict elaboration with kernel `decide`, **A** analytical, **C** computation (exact unless marked float), **H** hypothesis.

**Nothing in this record is qualified.** Native O5 remains unauthorized, and none was done.

**Intended theorem.** For the common null space of Lean's rotation generators (`planeK M i`, i < 8) and colour generators (c = 1, 2) on `Fermion 2`, every vector there is a complex multiple of `originalFixed52Seed`. That is, the null space is exactly the line spanned by the existing seed, and not merely of dimension ≤ 1.

## 1. A materially different and simpler route: Lean's native basis

The authorized plan was to construct an adapted vacuum and adapted basis in Lean, then derive equations in that basis. Before building that machinery, I tested whether Lean's **native** coordinate basis suffices. It does, and it removes the adapted vacuum and basis from the obligations entirely.

- **The torus.** Lean's gamma tables are xor permutations: `perm_i(b) = b xor m_i`, with m = (9, 11, 14, 10, 12, 15, 13, 8, 0). So the four commuting planes (0,7), (1,3), (2,5) and (4,6) act **diagonally** on native basis states (Γ_iΓ_j permutes b by xor 1, the native mode pairing) (C, checked over all 2²⁴ states). They are commutators of star planes, so they annihilate every common null vector.
- **The system.** [`native_system.py`](local-exact/native_uniqueness/native_system.py) ([summary](local-exact/native_uniqueness/native_system_summary_all.json)):
  - 79,712 native zero-weight states.
  - 5,516,160 equations: the coefficient of every output basis state of G·v, for the 36 plane bilinears and 3 colour bilinears (the Lean set plus its commutators).
  - **Coefficients in ℤ[i]** with absolute values at most 4, and no denominators. The generators are integer-scaled: `planeK M i = G_i/8`, and Lean's colour generator c is (√2/2)·C_c.
- **Consistency check against the qualified objects (C, exact over ℤ[i]).** The qualified integer seed (19,136 native states, blob `91c57e1f…`) lies entirely in the zero-weight set and satisfies all 5,516,160 equations exactly, with no reduction mod anything. This directly validates the equation construction against the object Lean already proves invariant (AJ, BE R3).
- **Negative result (C).** With only the 10 Lean generators (8 star planes and colour 1, 2), union-find elimination stalls at 18,016 live roots: most rows keep three or more terms. Adding the commutator equations is what makes the elimination reach one root. The stall is a limitation of two-term elimination, not a rank fact: the 2026-12-21 F_p rank computation in the adapted basis already found one free coefficient with exactly Lean's 10 generators (C).

## 2. The optimized elimination preserves the original obligations

[`native_elimination.py`](local-exact/native_uniqueness/native_elimination.py) ([summary](local-exact/native_uniqueness/native_elimination_summary_all.json)) runs union-by-size over F_p, with p = 2147483497 and i ↦ 415680079.

- **Size.** 79,711 steps (= n − 1, the minimum possible), each a kill or merge using one row. 177,922 row terms; maximum union depth 10; 3 rounds; 77 s.
- **Result.** One live root (unknown 52,678). 60,576 unknowns are dead, and the seed's support is 79,712 − 60,576 = 19,136, as expected.
- **Seed on the line.** The seed's coordinates mod p equal ρ_j·seed_R for every j, with seed_R ≠ 0 (C, all 79,712 coordinates).
- **Why the obligations are preserved.**
  1. Every equation is a valid consequence of invariance: coefficients of G·v, for G in the Lean set or its commutators (A).
  2. Each step only kills or merges using one valid equation, so union by size changes efficiency, not validity.
  3. The conclusion is the same mathematical statement as before: dimension ≤ 1, now in Lean's own basis.
  4. An independent re-check from scratch accepts the certificate.
- **Comparison.** The earlier adapted-basis fact certificate (250,227 facts, of which 235,940 are path compressions) is **retained** ([gz](local-exact/seed_elimination_pilot/adapted_fact_certificate.json.gz), SHA-256 `bb35655d…` uncompressed) together with its exporter and pilot receipt.

## 3. Checker soundness (L)

**Sequential checker** [`NativeUFChecker.lean`](local-exact/native_uniqueness/NativeUFChecker.lean).
- Union-find over a persistent trie; each record stores its own key.
- `check_sound` is proved and uses only `propext`, `Classical.choice` and `Quot.sound`.
- It is retained but could not be run at full size (§4).

**Static checker** [`NativeStaticChecker.lean`](local-exact/native_uniqueness/NativeStaticChecker.lean), the one used for the full check.
- The certificate is the *final* union-find map. Each unknown has a time-stamped record carrying its own justification (row, inverse, flip).
- `find_at t` follows only records of time < t.
- Theorems:
  - `find_at_sound`;
  - `checkEntry_sound`: a checked record is valid once all earlier records are valid and its row vanishes;
  - `all_valid`: induction on time;
  - `checkRange_spec`;
  - `line_of_checks`.
- No primality is used in this layer: inverses are supplied and checked.

## 4. One full kernel certificate check (authorized: 60 min, 4 GB)

Result: **all 79,712 unknowns are checked** (`checkEntry` and `finalEntry`) by `decide +kernel`. There are 114 segment theorems of 700 unknowns each, plus a gluing module.

- **Theorem.** `FCP.SeedStaticLine.native_line`: for every `c : ℕ → ZMod 2147483497`, if every record's row vanishes on `c`, then for all j < 79,712, `c j = 0` or `c j = ρ_j · c 52678`.
- **Root axioms.**
  - Each `seg`: `propext`.
  - `all_checks`: `propext`, `Quot.sound`.
  - `native_line`: `propext`, `Classical.choice`, `Quot.sound`.
- **Measured.**

  | Measure | Value |
  | --- | --- |
  | Segment time | 12.5–24.0 s, total 1,906 s |
  | Peak RSS | **3.27 GB** max |
  | Full sequential run | 1,913 s |
  | Data module | 27 s, 2.12 GB |
  | Stock `leanchecker` replay (sample: segments 0 and 113, gluing) | 34.5 s, 24.1 s, 12.3 s; all pass |
  | Recorded compute against the ceiling, including every calibration and failure | 2,844 s, plus about 1 min of unwatched checker compiles |

- **Not run (budget).** A full `leanchecker` replay of all 114 segments, estimated at 50–65 min.
- **Retained.** The certificate ([gz](local-exact/native_uniqueness/certificates/native_uf_certificate.json.gz), SHA-256 `63d852b1…`), the generators, the [manifest](local-exact/native_uniqueness/static_manifest.json) with source hashes, the [run log](local-exact/native_uniqueness/static_run_log.txt), the [runs](local-exact/native_uniqueness/certificate_check_runs.json) and the [receipt](local-exact/native_uniqueness/native_uniqueness_receipt.json).

**Unsuccessful approaches (measured, kept).** The kernel caches every intermediate value: about 0.5 MB per sequential step and about 1.1–1.5 MB per static entry.

| Design | Outcome |
| --- | --- |
| Sequential, one 5 MB module | about 6 GB true RSS; stopped manually |
| Structured data literals, 10k steps per module | front end over 4 GiB |
| 200-step hex chunks | kernel over 4 GiB in 32 s |
| One literal per step (80k literals) | front end over 4 GiB |
| 16 steps per literal | data fine; kernel over 4 GiB at 5k steps; 1,200 steps used 2.5 GB |
| `match` instead of duplicated `let` | no change in memory |
| Static with sequential leaf decoding | 2,000 unknowns over 4 GiB |
| Fixed slots, 2,000 or 1,400 unknowns | about 4 GB, one run over the limit |
| Fixed slots, **700 unknowns** | succeeded |

**Measurement correction.** The first watchdog followed `/proc/<pid>/task/<pid>/children` and **missed the `lean` process launched by `lake env`**, so it reported only lake's own memory (about 1.7 GB). It now sums RSS over the child's session.
- The peak-memory figures of the 2026-12-21 elimination pilot (1.72 GB) are therefore **unreliable**. That pilot may have exceeded its 4 GB ceiling without being detected; this is recorded here and in the handoff.
- The 2026-12-21 packed benchmark ran `lean` directly, so its figures stand.

## 5. Rank lifting applies to the actual coefficient ring (L for the generic layer)

[`NativeRankLifting.lean`](local-exact/native_uniqueness/NativeRankLifting.lean) provides:

- `prime_P`: `Nat.Prime 2147483497` by `norm_num`, with `maxRecDepth` raised;
- `ip_sq`: 415680079² = −1 in `ZMod p`;
- `reduce`: ℤ[i] → `ZMod p` via `Zsqrtd.lift`, with `reduce_apply`;
- `complex_kernel_trivial_of_mod`: for any square Gaussian-integer matrix, a trivial kernel mod p implies a trivial complex kernel, via `RingHom.map_det` and the injectivity of `GaussianInt.toComplex`.

All roots use only standard axioms; strict elaboration and `leanchecker` both pass.

**Why it applies here (A).**
- The coefficient ring is exactly ℤ[i]: native basis, integer-scaled generators (§1).
- The square system: rows are the records j ≠ 52,678, columns are the unknowns k ≠ 52,678, giving 79,711 × 79,711.
- `native_line` with `c 52678 = 0` gives injectivity mod p.
- The lift then gives: every complex solution c satisfies c = (c_R / seed_R)·seed, using the seed as the complex witness (it satisfies every row exactly over ℤ[i]).

**Remaining instantiation work (not done).**
1. State the ℤ[i] rows. Check `reduce(row) = certificate residues` per record (177,922 terms; segmented like §4).
2. Relate `Matrix.mulVec` to `dotN`.
3. Check the seed against the rows over ℤ[i] in the kernel.

## 6. Correspondence to Lean's actual generators: remaining obligations (A, scoped)

The equations are validated computationally against the qualified seed (§1). A Lean derivation still needs four pieces.

- **(a) Basis action.** Lean's Majoranas act on coordinate basis vectors as Θ_{b,c} e_m = s·i^odd·e_{m xor 2^k}, in the convention of `ops.py` (mode k = 3⌊b/2⌋ + c).
  - Leads: the qualified packed-record machinery, which already evaluates Lean operators coordinate-wise (AF–AJ, `BFSSMSYPackedBilinear`, `BFSSMSYNormalizedToggle`, `BFSSFixed52IntegerGather`, BE's `packedColorPlane`).
  - Next: confirm a lemma for arbitrary coefficient vectors, which the AN pilot's "arbitrary integer coefficient functions" statement suggests exists.
- **(b) Generator coordinate formula.** (G·v)_{m'} = Σ_terms co·phase·v_{m' xor mask}, for `planeK M i` = G_i/8 and colour c = (√2/2)·C_c.
  - Commutator identities give the extra planes and colour 0: `planeK_commutator`-type lemmas.
  - Per-row kernel check: about 16–48 terms. Popcount parity costs about 6 GMP xor-shift operations.
  - Estimated tens of minutes to 2 h of kernel time, segmented (H).
- **(c) Zero-weight support.** If v is invariant, then v_m = 0 outside the 79,712 listed states. This needs a **completeness** proof for the zero-weight enumeration, which cannot be done by kernel enumeration of 2²⁴ states.
  - Proposed: the weight is a sum over the three colours of per-colour 4-vectors on 2⁸ states. Completeness then follows from a 256 × 256 × 256 convolution structure, a finite check of about 10⁵ cases (A, H).
  - This is the main new obstacle identified this session.
- **(d) Assembly.** An invariant v has coordinates satisfying the rows, so by §5, v = λ·seed.

**Existence, uniqueness and correspondence stay separate.**

| Property | Status |
| --- | --- |
| Existence (the seed is invariant and nonzero) | Q |
| Uniqueness | C exact; F_p layer L in Lean's own basis; lifting layer L generic |
| Correspondence | A plus the C validation; formal pieces (a)–(c) open |

## 7. C: BX housekeeping

The receipt-artifact host (`productionresultssa31.blob.core.windows.net`) is still outside this session's allowlist, so the `.olean` hash cross-check remains pending. Nothing was retried.

The qualified endpoint implication and its unqualified antecedent `66·literalA < 25·literalMass` stay distinct. The endpoint is not reopened.

## 8. Next steps (Project Lead decisions within scope)

1. Correspondence pieces (a)–(c), starting with (c): the completeness structure is the genuinely new mathematics.
2. Instantiate §5 with the ℤ[i] rows.
3. Run a full `leanchecker` replay of the 114 segments when a budget is allotted. Prepare a strict qualification contract only after (a)–(d) are local.
