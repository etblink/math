# FIXED52: native seed uniqueness theorem in Lean (local strict replay), 2026-12-22

December 22, 2026 Pacific. Owner request of 2026-12-22 00:49: complete native seed characterization (support completeness,
native generator correspondence, rank lifting, full independent replay). Evidence labels as before: **Q** CI-qualified,
**L** local strict elaboration plus stock `leanchecker` replay, **A** analytical, **C** computation.
**Nothing here is CI-qualified.** No candidate is staged and no workflow was dispatched. Native O5 was not touched.

## 1. Result

For `v : Fermion 2` write `Inv v` for: `planeK pairedAlgebraData i v = 0` for the eight original star planes
(`i ≠ 8`), and `sourceFiberFermionColorGenerator pairedAlgebraData c v = 0` for `c = 1, 2` — exactly Lean's own
generators, with no adapted basis and no physical interpretation.

| Theorem (namespace `FCP.NativeUniquenessFinal`) | Statement | Label |
| --- | --- | --- |
| `native_invariant_pair` | for `Inv v`, `Inv w`: `x_v(sR) • w = x_w(sR) • v` (packed coordinate at the root state `sR = 10802545`) | **L** |
| `native_invariant_line` | a nonzero invariant `w` spans: every invariant `v` is `l • w` | **L** |
| `native_seed_characterization` | if the frozen seed is invariant and nonzero, every invariant `v` is a complex multiple of it | **L** (hypotheses: **Q**) |

The hypotheses of the last theorem are the content of qualified results: star-plane annihilation (FIXED52-AJ, run
48645709860), colour annihilation `frozenFiber_two_generators_zero` (BE R3 chain, run 49907672429) and `frozenPacked_nonzero`.
So **the common invariant space is exactly the line spanned by the existing seed**: existence **Q**, uniqueness **L**.
`frozenSeed` is the same expression as `BFSSFixed52NativeBinding.frozenFiber`; `originalFixed52Seed` is a positive real
multiple of it.

Root axioms of all three: `propext`, `Classical.choice`, `Quot.sound`. Replay status, timings and hashes: §6 and the
[receipt](local-exact/native_uniqueness/native_uniqueness_exact_receipt.json).

## 2. Proof architecture (simpler than authorized; the F_p route is superseded)

1. **Bracket lemma** (`NativeBracket.bivectorK_bracket`): `[K(A), K(B)] = K(AB − BA)` on the original Fock space for skew `A`.
   Proved from the qualified covariance `[K(A), γ_k] = Σ_p A_pk γ_p` (LB1C1, run 43901524171) by the Leibniz rule, once for
   an arbitrary ring. The historical gate W0C2B2 (same statement, via gamma-centrality of the defect) stopped after two
   native REDs; it remains unqualified, and this file is an independent local proof.
   *Engineering lesson (measured):* with typeclass scalar actions the instantiation timed out even at 4M heartbeats; the
   elaborator unfolded the Majorana operators (813k `DFunLike.coe` unfoldings) after the generic and concrete `•`
   instances failed to unify reducibly. Passing scalars through a plain function `ψ c = c • 1` with explicit laws, and
   specialising with all operator data abstract, compiles in 10 s.
2. **Packed equations** (`NativePackedEquations`): invariance ⇒ packed-coordinate equations for the 8 star planes,
   all 28 commutator planes and colour planes `(0,2)`, `(0,1)` (qualified transport lemmas). Colour 0 is not needed
   (measured: elimination without it still reaches one root).
3. **Coordinates** (`NativePhase`, `NativeGenerators`): `θ_p θ_q x` at `m` is `i^e · x(m ⊕ e_p ⊕ e_q)` with `e`
   computed from the prefix parities of `m` (`pair_apply`, from Lean's `paritySign`/`popcountWidth`); each generator is
   an explicit term list (`star_eval`, `comm_eval`, `col_eval`).
4. **Correspondence** (`NativeTermLink`): the certificate's 38 literal term lists equal the nonzero parts of Lean's own
   lists (`tn_eq`, kernel `decide` per generator against `starPartner`, `starRowSign`, `pairedLabelEquiv`), so the
   certificate rows are Lean's generator rows; `invariant_rows`.
5. **Support** (`NativeSupport`, `NativeInZSpec`): the four torus planes `P07, P13, P25, P46` are diagonal with row
   `2i F_k(m) x(m)`, `F_k` linear in the bit counts of the eight octal digits; the table-based test `inZ` is exactly
   `F_0 = … = F_3 = 0` (`inZ_iff`, tables checked entry by entry). Hence invariant vectors vanish off `inZ`.
6. **Completeness** (`NativeComplete`): every `inZ` state is a certificate unknown, via the bucket decomposition
   `inZ s ⇔ tabL lo + tabH hi = target` (16 kernel checks, no `2^24` enumeration).
7. **Exact certificate** (`NativeExactChecker`, 309 segment modules, `ExactLine`): a static time-stamped union-find
   certificate over exact Gaussian rationals (`(a + b i)/d`), so the conclusion is directly over `ℂ`. Records store
   the generator and output state of their row; `derive` recomputes the row from Lean's term lists and checks every
   column's state. Soundness (`line_of_checks`) is generic.
8. **Assembly** (`NativeUniqueness`): rows vanish (`derived_rows`), the line is deterministic (`coord_cert`),
   coordinates off the certificate vanish (support + completeness), hence `coord_line`, `invariant_pair`, `invariant_line`.

**Rank lifting is no longer needed.** The 2026-12-21 F_p certificate (114 segments, kernel-checked) and the generic
`complex_kernel_trivial_of_mod` remain valid **L** evidence of the same dimension bound and are retained, but the final
theorem does not use them: exact ratios turned out tiny (height ≤ 26, denominators dividing 6; measured), so an exact
certificate over `ℚ(i)` is cheaper than instantiating the determinant argument.

## 3. Exact elimination (C, then L)

Union-by-size over `ℚ(i)` on the 5,436,544 equations without colour 0: 79,711 steps (the minimum), one root
(unknown 52678, state 10802545), same pivot order as the F_p run. Rows recomputed from Lean's term lists agree with
the earlier rows up to a constant per generator (`+1` star, `−1` commutator, `−1` colour (0,2), `+1` colour (0,1));
0 mismatches over all 79,711 records. Maximum surviving terms per row: 28.

## 4. Kernel engineering (measured)

* First probe: 0.21 s and 15 MB per record. Profile: the zero-weight test dominated (2.2 ms per call with integer
  arithmetic). Natural-number sums: 0.7 ms; two table lookups: 0.3 ms. Precomputed phase constants, unit coefficients,
  and testing `inZ` before forcing term values brought 200 records from 41.6 s to 19.7 s (87 ms and 7.5 MB per record
  marginal). Leaf lookup in the record tree costs about 1.4 ms when uncached.
* Two data defects were caught by compiled `#eval` before any long kernel run: the final time bound (`T` must exceed the
  last record time) and the group order used by `flip` (518 records; Python sorted columns, Lean groups in generator-
  term order). Both were generator issues, fixed in `emit_lean.py`.
* Segments: 10 × 500 records (48–68 s, 5.6–7.2 GB), then 299 × 250 records (about 22–37 s, 3.7–4.6 GB), re-segmented
  so a segment could run beside other work.
* Completeness: one 4,096-entry decision exceeded 7 GB; eight 512-entry decisions took 5–19 s each. The first
  completeness design (filtering all `4^8` digit-count tuples) also exceeded 7 GB and was replaced by the bucket form.

## 5. Unsuccessful or superseded approaches (kept)

* Typeclass-generic bracket instantiation (timeouts, §2.1). The historical W0C2B2 route is not reopened.
* `inZ` with integer arithmetic; a full `4^8` tuple filter; one-shot 4,096-entry decisions (memory).
* F_p certificate plus determinant lifting: valid, superseded by the exact route.

## 6. Replay and measurements

See the receipt for every compile and replay run (time, peak RSS, exit), source and olean SHA-256, the exact
certificate SHA-256, and the generator scripts (`native_uniqueness/exact/`). Summary filled in at the end of the run:
* **Kernel check:** all 309 exact-certificate segments passed strict elaboration (`decide +kernel`): 8,812 s in total,
  peak 7.23 GB (a 500-record segment; 250-record segments 3.0–4.6 GB). Gluing `ExactLine.all_checks` (`propext`,
  `Quot.sound`), then `NativeUniquenessFinal` (standard axioms).
* **Stock `leanchecker` replay: 343 of 343 modules passed** (every new semantic, data and check module, all 309 segments,
  `ExactLine`, `NativeUniquenessFinal`); 11,327 s in total, peak 7.30 GB. One segment (`ExactSeg9`) first exceeded a 6 GB
  watchdog during replay and passed at 9 GB (62 s, 6.97 GB); the overrun is recorded.
* The gluing module first used a single 309-way `omega` case split, which ran for over 9 minutes without finishing;
  it was replaced by a chain of range-cover steps (15 s).
* Compute: about 2.4 h of segment checks and 3.1 h of replay, partly on two cores in parallel; all measured.

## 7. Scope and what remains

* The theorem is about Lean's actual generators on Lean's actual `Fermion 2`; it is not a statement about the physical
  Spin(9) × SU(2) group action beyond these generators, and makes no physical claim.
* To qualify: a strict CI contract with source and consumer reports, the 309 segment modules (or a regenerated
  equivalent), and an independent consumer; the generated data module (8.8 MB) is regenerable from the committed
  certificate and generators. Not staged.
* The combination with existence uses qualified results by content (hypotheses), not by import; a CI consumer should
  import AJ/BE directly.

**Update (2026-12-22, day):** the qualification candidate is
[FIXED52-BY](FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_CONTRACT_2026_12_22.md) (`NativeSeedCharacterization`, AJ/BC/BE imported
directly; group form added). The bracket lemma has its own candidate,
[W0C2B3](W0C2B3_LIE_BRACKET_CONTRACT_2026_12_22.md). `NativeUniquenessFinal` above is unchanged and superseded.
