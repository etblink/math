# FIXED52 reusable techniques and obstructions (2026-12-21)

These are techniques and negative results from the FIXED52 native-O5 scoping that are worth reusing elsewhere. Each entry gives its evidence label, where it applies, where it fails, and its source. None is a qualification claim.

## T1. Lane-packed integer arithmetic in the Lean kernel (C, measured)

**Idea.** Kernel `Nat` arithmetic is GMP-accelerated, but each kernel reduction step has a fixed overhead of about 0.1–0.5 ms. Pack the j-th entries of K independent vectors into one natural number, using K lanes of W bits: X_j = Σ_k x_j^{(k)}·2^{Wk}. One traversal of a sparse operator then serves all K vectors, since scalar × packed and packed + packed act lane by lane as long as lanes do not overflow.

**Measured** (S3|S3 sector-2 model operator, 400 rows, 7,105 nonzeros, mod p = 2147483497; stock `leanchecker` replay time):

| Lanes K | Gain, unreduced | Gain, with per-lane reduction mod p |
| --- | --- | --- |
| 16 | 18.9× | 14.2× |
| 64 | 66.1× | 43.6× |

- Reduction cost was about 0.06 ms per lane op.
- Saturation model (H): the gain is K·b/(a + r·K), where b is the baseline cost per row (8 ms) and a is the accumulation cost per row (about 7.8 ms). With per-lane reduction it saturates near b/r ≈ 130×.

**Rules.**
- Lane width W > log₂(max row nnz · (p − 1)²). 68 bits were needed here.
- Reduce only when lane growth forces it. Unreduced exact-integer lanes grow by about log₂(row norm) bits per product. Characteristic 0 needs no CRT, at the price of growth.
- Signed values: split into positive and negative parts (four products for a bilinear form); no borrows. Verified, including a rejected negative control.
- Input must be pre-packed or packed in the kernel. In-kernel packing costs one step per element. Kronecker packing of a single dot product therefore gains **1×** once packing is counted.
- Input elaboration in the front end costs about 1–2 ms per element, for both trees and hex literals. This bounds every design at this scale.

**Use when:** at least 100 vectors share one operator sequence, for example Krylov runs from many start vectors, many right-hand sides, or batched Gram rows.

**Not useful when:** vectors are processed one at a time, as in a sequential Krylov chain from one vector, or operators differ per vector.

**Source:** `research/computational/python-first-20261124/bfss-physical-implication/local-exact/packed_kernel_benchmark/` (generator, runner, `results/`), and memo `FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md` §2.

## T2. Exact rank obstructions for degenerate evaluation points (C exact, A explanation)

**Setting.** Polynomial identities in the invariants s, u, v of g = (d₀², d₁², d₂²), of weighted degree n, are identified from values at fixtures d. Tensor kinds also carry a factor z^j = g_k^j with j ≤ 2.

**Obstructions.**
- *Two equal values (the Δ = 0 locus).* Every polynomial divisible by the discriminant Δ (weighted degree 6) vanishes there.
- *A zero value (v = 0).* Every multiple of v (degree 3) vanishes there.
- *Both kinds of degenerate point together.* Multiples of Δ·v (degree 9) vanish on all of them. So scalar kinds with n ≥ 9 are never identified by degenerate fixtures alone.
- *Tensor kinds at repeated points.* The rows for I, G and G² become dependent, because G has two distinct eigenvalues.

**Measured over fixtures with digits 0–12:**
- With degenerate fixtures only, 18:scalar reaches rank 11/12, 14:tensor 19/20, 16:tensor 23/25 and 18:tensor 26/30. Every other kind is identified.
- With every cheap fixture (a zero, or all three values equal), these expensive fixtures are still needed:

| Kind | 10s | 12s | 14s | 16s | 18s | 8t–18t |
| --- | --- | --- | --- | --- | --- | --- |
| Expensive fixtures | 1 | 2 | 3 | 4 | 6 | 1, 1, 2, 3, 4, 6 (lower bound 5) |

**Cost proxy:** the cyclic dimension of the seed is 9–25 at cheap fixtures, 139 with two equal nonzero values, and 151 at generic fixtures.

**Reuse:** any fixture-based identification of invariant polynomials. Never assume that a cheaper fixture class preserves identifiability; compute the restricted rank exactly.

**Source:** `.../local-exact/degenerate_fixtures/` (`degenerate_design_ranks.py`, `cheap_class_designs.py`, `degenerate_cost_proxy.py`).

## T3. Reflective elimination certificates over ZMod p (L pilot)

**Idea.** Record a union-find elimination as *facts*: sparse forms f = α·row + Σ μ_i·f_i over earlier facts. Prove one general soundness theorem (`check_sound`: if every row vanishes, every fact vanishes). Then check each concrete certificate by `decide +kernel`, without `native_decide`.

**Measured:** about 8 ms per fact, near-linear, for prefixes of 4,000 and 8,000 facts. (The 1.7 GB peak reported on 2026-12-21 is **unreliable**: the watchdog missed `lean` under `lake env`; see T5.)

**Reuse:** any exact rank or dimension upper bound over a finite field, such as invariant counting or identifiability certificates. Lifting to characteristic 0 needs a separate determinant (minor) argument.

**Source:** `.../local-exact/seed_elimination_pilot/` (`SeedElimChecker.lean`, `pilot_receipt.json`).

## T4. Native-basis invariant counting with commutator equations (C exact, L for the F_p layer; added 2026-12-22)

**Idea.** In a basis where a maximal torus acts diagonally (here, Lean's own `Fermion 2` coordinates, whose gamma tables are xor permutations), restrict to the zero-weight states. Write the coefficients of G·v as equations over ℤ[i], using the Lean generators **and their commutators**. The commutator equations make almost every row two-term, so union-by-size elimination reaches the minimum n − 1 steps.

- With the Lean set alone, two-term elimination stalls (18,016 roots): a heuristic limit, not a rank fact.
- Validate the construction by checking the known invariant vector exactly over ℤ[i].
- Lift to characteristic 0 by a square-minor determinant argument: `complex_kernel_trivial_of_mod` (L, generic over any square Gaussian-integer matrix and p = 2147483497).

**Reuse:** any "the invariant space is exactly this line" statement where an adapted basis would otherwise be needed.

**Source:** `.../local-exact/native_uniqueness/` (`native_system.py`, `native_elimination.py`, `NativeRankLifting.lean`).

## T5. Static time-stamped elimination certificates and kernel memory budgeting (L, measured; added 2026-12-22)

**Idea.** Replace a sequential union-find replay by the *final* map. Each unknown carries a record (time, parent, ratio, row, inverse) checked independently against `find_at t`, which follows only earlier records. Soundness follows by induction on time (`all_valid`). Independence lets the check be split into any number of modules, each under a memory ceiling.

**Measured:**
- 79,712 records in 114 segments of 700: 12.5–24 s and at most 3.27 GB each.
- Kernel memory runs about 0.5 MB per sequential step and 1.1–1.5 MB per static entry, because the kernel caches intermediate values.
- Front-end literal elaboration grows per literal; fixed-width bit slots in a few large natural-number literals keep it bounded.

**Measurement rule.** Measure peak RSS over the whole process session (`watch_run.py`), never just the direct child: `lake env` hides `lean` from a child-only watchdog.

**Source:** `NativeStaticChecker.lean`, `gen_static.py`, `run_static_all.sh`, `native_uniqueness_receipt.json`.

## T6. Bivector bracket on the original Fock space, and the scalar-instance pitfall (L; added 2026-12-22)

`NativeBracket.bivectorK_bracket`: `[K(A), K(B)] = K(AB − BA)` for skew `A`, from the qualified covariance
`[K(A), γ_k] = Σ_p A_pk γ_p` (LB1C1) by the Leibniz rule, proved once for an arbitrary ring. Reuse: any commutator of
quadratic Majorana generators (e.g. torus and commutator planes as consequences of the star planes).
**Pitfall (measured):** instantiating a lemma stated with `[Module S R]` on `Fermion 2 →L[ℂ] Fermion 2` made the
elaborator unfold the Majorana operators (timeouts at 4M heartbeats). Fix: pass scalars as a plain function
`ψ c = c • 1` with explicit laws, and specialise with all operator data abstract before substituting. The same
symptom (recursion depth, heartbeat timeouts) appears in the historical W0C2B2 REDs.

## T7. Exact certificates with derived rows; completeness without `2^24` enumeration (L; added 2026-12-22)

* Static union-find certificates over exact Gaussian rationals (`NativeExactChecker`): records carry generator and
  output state, not coefficients; `derive` recomputes each row from Lean's own term lists and checks every column's
  state. Conclusion directly over `ℂ`; no modular rank lifting. Small ratios (height ≤ 26 here) make this cheap.
* Generator correspondence by kernel `decide` of literal term lists against Lean's label and sign definitions.
* Support from diagonal (torus) generators and completeness by a two-table bucket decomposition of the zero-weight test.
* Kernel cost model (measured): ~5 µs per kernel step; integer arithmetic and uncached tree lookups dominate; test cheap
  conditions before forcing values; keep each `decide` over at most ~512 cases.

## T8. Direct consumption of closure results, group form by derivatives, sharded kernel certificates (qualified: FIXED52-BY GREEN, run 51232966025; added 2026-12-22)

* A consumer can import qualified modules from the custody-checked BU closure (artifact 17327040900) beside new local
  modules, using BW's `oai` and `restore` modes unchanged: AJ (`diagnostics.BFSSFixed52GlobalAudit`), BC and BE
  (`diagnostics.Fixed52ExchangeChunks.SeedKBinding`) and AK (`diagnostics.BFSSFixed52ExponentialFixed`) are all in it.
  Importing it costs about 11.6 GB peak and 55 s per module (measured). Check first that every OAI import lies in the
  source closure of BW's 57 targets, so the merged root stays overlap-free.
* Group-level invariance from Lie-algebra invariance and back: forward by AK/BD (exponential of an annihilating
  generator; ZYZ factorisation of the gauge group with colours 2, 1, 2); converse by uniqueness of derivatives of a
  constant curve, with HBD62's `planeUnitary_hasDerivAt_zero` and G6Z's colour-flow derivative. `NativeGroupForm`.
* Kernel certificates sharded across CI jobs: compile with fixed `-R` and flags (then `.olean` bytes are deterministic,
  checked locally) so the consuming job can require byte identity of the shared dependencies, a custody link between jobs.
* Contract: `FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_CONTRACT_2026_12_22.md`. Not qualified until a GREEN.

## T9. Unconditional skew-K Lie bracket (qualified: W0C2B3 GREEN, run 51220489437; added 2026-12-22)

The bracket of T6 closes the historical W0C2B2 obligation and the prospective W0C2B3 target: W0C2A's exact defect is
zero for skew `A` (any `B`), and the four frozen W0C2B2 roots follow, root 3 by rewriting the defect to `0` rather than
expanding commutators. Contract `W0C2B3_LIE_BRACKET_CONTRACT_2026_12_22.md`; record `W0C2B3_GREEN_2026_12_22.md`.

## T10. Rotation sectors by λ₂ + λ₃; polarising a qualified weighted square (added 2026-12-23)

* **Label sectors by λ₂ + λ₃.** Classical bound, channel condition and global form bound all depend on it. Keep half of the Yukawa
  term inside the colour-direction average: the bracket is then the frozen operator, so supersymmetric cancellation survives (A).
  `research/rwe-crosswalk-20261223/SECTOR_BOUND_LAMBDA2_PLUS_LAMBDA3_2026_12_23.md`.
* **Mixed anticommutators from equal-norm squares.** `Q_w² = Q_z²` at `w, z = e_a ± e_b` (CSQ-E0b0). `MixedAnticommutators.lean` (L).
* **Skew-form lower bounds without eigenvalues.** Use a partial complex structure `J³ = −J` with one plane removed as the test
  operator. `RotationalEnergyBound.lean` (L).

## T11. Closed-operator relations, confining weights, and generators as anticommutators (added 2026-12-23)

* **Core relation to closed operators.** Polarise, pass to the joint closed graph in both arguments, then use symmetry and density.
  Avoids products of unbounded operators and functional calculus. `ClosedMultiplet.lean` (L).
* **Compactness from any weight tending to infinity.** One bump cut-off per ε; local Rellich reused. `LinearMomentCompactness.lean` (L).
* **Finitely many fixed colour directions replace a moving frame** when cut-offs are homogeneous of degree 0 (A; RWE, `cell-argument.md`).
* **A generator written as `Σ{Q, Λ}` with Λ of linear growth kills `L²` zero modes** with one radial cut-off and no decay input (A).
* **Overlay root.** Lean resolves a package from the first root that contains it: merge olean trees by symlink (`cp -rs`), not by path order.

## T12. Covariance by one commuting matrix; opaque core operators (added 2026-12-23)

* **Covariance.** `J` acts correctly on a field built from gamma matrices exactly when its matrix commutes with `K = J − (i/2)γ^iγ^j`. Products, sums and
  `γ^iγ^j` itself then need no index computation. `RotationAlgebra.lean` (L).
* **Traces by a missing direction.** A product of five gammas is traceless because some ninth matrix anticommutes with all of them. `RotationMultiplier.lean` (L).
* **Concrete smooth core.** Prove in an abstract algebra, rename the concrete operators, make them `local irreducible`, and only then evaluate on a function.
  Unfolding them inside an application exhausts the elaborator. `CoreRotation.lean` (L).
* **Test-function estimates replace regularity** for statements about vectors in a closed graph (A; RWE `12fac40f`).

## T13. From a core estimate to a group statement (added 2026-12-23)

* **Generalize before applying.** To use an abstract lemma on the concrete smooth core, state every hypothesis with `have`, `revert` them, `generalize` each concrete
  operator to a variable, `intro`, then apply. Direct application timed out; this form checks in seconds. `CoreEstimate.lean` (L).
* **A dominating core function instead of a multiplication operator.** State a cut-off bound with any core `G` satisfying `|x||∇χ||f| ≤ |G|`. With `G = K(f − g)`, `g` a core
  approximant of the limit, no dominated convergence and no `L²` multiplier is needed. `WeakRotation.lean` (L).
* **Cut-offs need not have compact support** when every function is a test function. An explicit `smoothTransition(2 − h|x|²)` is provably radial; Mathlib's chosen bump function is not. (L)
* **Weak annihilation to invariance.** Differentiate `⟨a_t, ψ⟩` under the integral, using commutation of the generator with the action for a uniform bound; no Stone theorem. `PairingDerivative.lean` (L).
* **Kernel cost of exponentials on Fock space.** Prove identities between operators and pass to vectors through `Unitary`; the same identity stated on vectors timed out in the kernel. `ZeroModeInvariance.lean` (L).
* **Sharp Frobenius bounds by convexity:** `(aA − bB)² ≤ (a + b)(aA² + bB²)` entrywise, when both products have the same norm. `MultiplierSize.lean` (L).

## T14. Linear estimates close themselves; compactness instead of constants (added 2026-12-23)

* **A linear a priori estimate extends to the closure by itself.** Apply it to differences of approximants. Projection onto sectors is unnecessary. `LocalAngularDomain.lean` (L).
* **A cut-off with small `|x||∇χ|`** (`smoothTransition(2 − h log(1 + |x|²))`) replaces strong convergence by boundedness in weak-limit arguments. `LocalAngularDomain.lean` (L).
* **Uniformity over representation types from compactness.** Local compactness and a statement about limit points give uniform results without a Casimir bound, at the cost of the rate. `NonsingletEscape.lean` (L).
* **Before formalizing a constant, ask what depends on it.** The 36-plane constants were confirmed and are not needed.

## T15. Restriction of rotation types without branching (added 2026-12-23)

* **Highest-weight vectors generate under the smaller algebra.** If the raising conditions express the missing generators through the remaining ones, a type is generated by the rotations fixing an axis. Induction on words; no
  irreducibility, finite dimension or characters. `WeightRestriction.lean` (L).
* **Bounds by compression.** To bound a symmetric operator on a finite-dimensional module it is enough to bound it on vectors of one weight, if every eigenspace must contain that weight. No spectral theory of the
  unbounded operator. `CompressionBound.lean` (L).

## T16. Sharp quadratic fermion bounds without spectra (added 2026-12-23)

* **`P − Pᵀ` certificates.** For Majoranas, `Σ (P − Pᵀ)_rs θ_r θ_s ≥ −tr P` whenever `P` is a sum of Hermitian projections. To bound a quadratic form with one-body matrix `A`, guess `P = A₊` as a product of commuting projections.
  The bound is sharp and needs only matrix identities. `FrozenInequality.lean` (L).
* **Slices as a linear map.** Restrict core functions to an affine subspace and take `L²` there. Operators of the full core stay symmetric with respect to that map, so abstract inequalities apply to each slice. `SliceBound.lean` (L).
* **Diagnosing timeouts.** Replace the last step by `sorry` first. If the pieces pass, the declaration only needs a larger budget. `SliceBound.lean`.

## T17. From one irreducible copy to a whole type; quotients by symmetry (added 2026-12-23)

* **One vector is not a type.** A form bound on every irreducible copy does not give the bound on their sum. State generation lemmas for a *set* of highest-weight vectors; the proofs do not change. `WeightRestriction.lean` (L).
* **Descent without injectivity.** If operators are symmetric for a semi-inner product `⟨e f, e g⟩`, they preserve `ker e` and act on the image. A linear section then turns the module into operators on a finite-dimensional inner product
  space. `TypeBound.lean` (L).

## T18. Change the frame, not the function (added 2026-12-23)

* **Frame-free relations.** If a result uses only the canonical and Clifford relations, apply it to rotated coordinates, momenta, Majoranas and gamma matrices. This gives every direction without unitary actions, spin lifts or
  covariance proofs. `FrameChange.lean`, `FrameSlice.lean` (L).
* **Turning weights.** On a finite-dimensional module, conjugation by one exponential turns generators and highest-weight vectors; a constant-derivative argument in a Banach algebra is enough. `FrameExp.lean`, `FrameWeights.lean` (L).
* **Instance copies.** Definitions with values in linear maps of the smooth core abstract their instance proofs. Prefer the generic operator applied inline. `FrameField.lean`.

## T19. Integrating slice bounds; keeping the kernel away from the Fock space (added 2026-12-24)

* **Choose the frame after fixing the slice.** The frame may depend on the frozen vector in any way, even discontinuously, because the comparison is made slice by slice and only then written in one fixed chart. No measurable
  choice of frames is needed. `ValleyForm.lean`, `ValleyBound.lean` (L).
* **Kernel memory.** `Complex.re t` is a projection, so the kernel evaluates `t`. If `t` contains an operator on the Fock space, wrap the real part in a definition, prove inner-product identities for a general index type, and
  let the kernel compare arguments. `ValleyForm.lean`.

## N1. Negative results recorded with these techniques

- **Enclosure.** Enclosures do not reduce O5 cost: precision is not the bottleneck.
- **Truncation and dropping.** Seed truncation, section dropping and family dropping all fail.
- **Cancellation.** The cancellations are contingent on the coefficients: the frozen trial is the Rayleigh minimizer.
- **Generator sets.** Two-term elimination with only the 10 Lean generators stalls in the native basis (T4).
- **Monolithic kernel certificates.** Every single-module or sequential design for the 79,712-unknown certificate exceeded 4 GB (T5).
- **Typeclass-generic operator algebra.** See T6.
- **`SourceEnd` against bare linear maps.** Mixing `Module.End` and `→ₗ` instances on the smooth core exhausts the kernel; prove for abstract maps and instantiate (T10).
- **Orbital against superspin labels.** `128 ⊗ [ℓ odd]` and `128 ⊗ [ℓ even]` have the same Spin(9) types; 44 + 84 has no such symmetry. A mismatch of labels is not a mismatch of types (T11).
- **Centrality-first bracket route.** W0C2B2 R1/R2 stopped at root 3 (kernel timeout in an expanded `abel`; recursion depth on the actual defect). The bracket-first route of T9 avoids both.
- **Monolithic completeness decisions.** A 4,096-case decision and a `4^8` tuple filter each exceeded 7 GB (T7).
- **Witness support.** No witness with fewer than 16 sections, or with lower maximal degree, certifies the margin. No family form is negative semidefinite.

**Sources:** memos `FIXED52_ENCLOSURE_ROUTE_SCOPING_2026_12_21.md`, `FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md` and `FIXED52_SEED_PILOT_VARIATIONAL_AND_DECISION_SUFFICIENCY_2026_12_21.md`.
