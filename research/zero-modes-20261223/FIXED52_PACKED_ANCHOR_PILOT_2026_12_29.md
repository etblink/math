# FIXED52 packed anchor: bounded native source-identity pilot

2026-12-29 Pacific. Lead continuation after integrating the Assistant's sharp Hardy and reduced-trial work at `f113c237fc830408083f0bacd32028a25a51dddd`. **A+C only, not Lean or Q.** The aim is to prove the original FIXED52 margin `23·literalA < 10·literalMass` (conditional endpoint L). Do not start general O5 contractions; this is deliberately a low-order source-binding pilot.

## 1. Reuse and why this is a distinct pilot

The previous [O5 checkpoint](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O5_RESEARCH_CHECKPOINT_2026_12_22.md) rules out degenerate fixtures or integer packing as shortcuts to *full* O5. Both results stand. We use a degenerate point only for degree-two invariants, where one point determines the coefficient, and for higher-degree point checks. The inexpensive procedure below is sparse addition of signed occupation coordinates, **not** large-integer lane packing or the adapted-representation S3|S3 pilot.

Donors at the frozen baseline:
- FIXED52-E (Q), `FCP.BFSSFixed52.packedAxisEight_original`, `coreY_anchorRay` in `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52YukawaAnchor.lean`. The literal packed contraction acts on the original carrier with factor i.
- `BFSSMSYPackedCarrier.lean`: `packedCarrier : PackedCoordinates ≃ₗᵢ[ℂ] Fermion 2`, `packedCarrier_norm`.
- `lean/diagnostics/BFSSFixed52PackedSeedAudit.lean`: `literalPackedSeed` from `seedCoefficient`; `originalFixed52Seed := (1 / Real.sqrt 8072064 : ℝ) • packedCarrier literalPackedSeed`. Thus the computation's normalization is the literal one, not an arbitrary fitted scale.
- `BFSSFixed52SeedRecords.lean`: `seedCoefficient_eq_recordSeed`, `lookupBlock_eq_recordSum`, reusable sparse records; use existing support theorems rather than rechecking all 2^24 masks.
- FIXED52-BY (Q) `groupInv_iff_mem_span` plus its invariant-seed donors (actual colour and star-plane actions); FIXED52-AL (Q) `original_fixed52_core_rotation_covariant` (HaarAudit); FIXED52 gauge covariance donors. Reuse only the generator rotations and finite colour sign/permutation rotations needed below. Check exact hypotheses at binding; no assertion of a new theorem in Lean.
- [FIXED52-BY record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BY_GREEN_2026_12_23.md); [sharper Hardy report](../zero-modes-claude-reduced-20261229/SHARP_HARDY_AND_REDUCED_TRIAL_LEAN_2026_12_29.md).

## 2. Eight-swap contraction on the literal seed

Write B = packedAxisEight; K = iB; Y = iB/√2 at anchorRay. For paired spin index j in 0..7 set a=3j+1, b=a+1, gamma sign g=+1 for j<4 and −1 otherwise. For an input mask m write m_a,m_b in {0,1}. In the two terms of the literal sixteen-term contraction with s=2j and s=2j+1, the predecessor is the same: m xor 2^a xor 2^b. The parity signs from the low-bit masks reduce to (-1)^m_a and -(-1)^m_b. Therefore the sum sends an occupation basis vector m to

```
g * 2*(m_b - m_a) * basis(m xor 2^a xor 2^b).
```

It is zero when the two bits agree and flips the sign under reversing a swap. Consequently B is real skew-adjoint; iB is self-adjoint. Each orbit preserves all eight colour-0 (spectator) bits and the empty/full/singly occupied classes of the remaining pairs. If there are d singly occupied pairs, the invariant cube has 2^d coordinates, at most 256. This is a decomposition of the *literal anchor operator*, not a replacement model.

The literal sparse seed has 19,136 nonzero coordinates and norm squared 8,072,064. Its support lies in just 2,392 cubes comprising 39,856 possible masks (of 16,777,216 total). Cube sizes: 48×1, 992×4, 1088×16, 256×64, 8×256. This substantially shrinks the finite certificate for this specific anchor. The first contraction has support 17,856 and exact norm squared 430,510,080. It reproduces the existing anchor coefficient −84 at mask 41728.

For the original normalized seed v,

```
||Y(anchorRay) v||² = 430510080 / (2 * 8072064) = 80/3.
||K(anchorRay) v||² = 160/3.
```

More generally the even moments are ||B^p seed||²/(2^p*8072064), and odd moments vanish (real skew-symmetry). Exact checks for p=0..8 are in the receipt. Pairing was cross-checked against the literal unpaired sixteen-term rule at each of the eight iterations. Dropping the last four negative gamma signs changes the result; omitting the normalization or phase also changes a nonzero moment.

## 3. Comparison with the frozen source data

Use the ten sections containing only S rows: degree 1,2,3,4,6 at both widths. At fixture 001 the invariant s=1 and u=v=0, so their row polynomials are ordinary polynomials in Y. Constructed from the literal manifest, without reading frozen coefficients for the moments. Exact results agree for all 55 unordered mass records and all 55 frozen y records (including degree-parity zeros) of those sections **at this point only**. For y the calculation is the one-sided Y expectation; its native Zn/convention binding remains separate. Three frozen degree-zero tau records equal 27 times the degree-two mass anchor value, as predicted below.

No Phi/H3, beta, v, nu, t contractions were performed. No all-x certification for higher degrees follows from these comparisons. No general evaluation speed claim follows; Python exact checks took seconds locally, but native kernel time is unmeasured.

## 4. First global identities to formalize

A. Define the linear map L(x)=originalTrialCore pairedAlgebraData originalFixed52Seed .S 1 x, and its real Gram form G(x,z)=Re⟨L(x),L(z)⟩. Invariance of the seed and operator covariance make G invariant under the simultaneous spatial and colour action on the real 9×3 coordinate space. Only finite proper coordinate rotations are needed:

- For distinct coordinates (i,a),(j,b) with i≠j, choose a spatial double sign flip of i and a spare axis different from j. Thus the off-diagonal coefficient changes sign and is zero.
- If i=j and a≠b, flip colour a and the third colour; same conclusion.
- Proper quarter turns, in the spatial and colour groups, carry any coordinate basis vector to any other up to sign; diagonal coefficients are equal.

Thus G(x,z)=C ⟨x,z⟩_R, C=G(anchorRay,anchorRay)=80/3 if the finite anchor computation is formally bound. For general abstract real inner product target, the finite argument should be short; bind once to Fermion 2.

B. Each width's degree-one section is exactly c_w L, with c_0=132013055514057333800960 and c_1=−999999999999999983222784 from the literal rows. Hence for w,w' in {0,1}:

```
gM(sec(w,1),sec(w',1))(x) = c_w*c_w'*(80/3)*||x||².
gT(sec(w,1),sec(w',1))(x) = 27*c_w*c_w'*(80/3).
```

The tau formula is the coordinate derivative trace of the linear map. Check the exact native gT convention before binding. This gives three mass and three tau frozen records with one normalized seed (N=1 in the reduced Source convention, or the same common factor if the original consumer adopts another scaling). This is an **analytical derivation using a finite result C**, not a native theorem yet. No general polynomial-invariant classification or interpolation needed for this first group.

## 5. Next bounded Lean work

First prove the eight-swap formula for arbitrary packed coordinates, and the exact sum-of-squares 430510080 for B(literalPackedSeed). Exploit the cube partition or chunked sparse seed records; keep certificates local (at most 256 coordinates per cube), aggregate by finite sums, prove completeness of support via the swap formula. Avoid enumerating all 2^24 coordinates in kernel reduction or unfolding Fermion 2; stop and report timing/obstruction if this simple target strains memory. Check normalization against originalFixed52Seed, reuse packedCarrier_norm. Bind the six global low-degree mass/tau statements in §4 against the actual frozen rows. Only then consider cheap fixtures covering more degrees. No new gate, qualification change, large O5 run or zero-mode existence claim. This is a shared prerequisite for both trials; prioritize the original.

## Reproduction

From the pinned baseline (or a descendant with the three input blobs unchanged), with Python 3.10+ and assertions enabled:

```sh
python research/zero-modes-20261223/checks/fixed52_packed_anchor_pilot.py --root . > /tmp/fixed52_anchor.json
cmp /tmp/fixed52_anchor.json research/zero-modes-20261223/checks/fixed52_packed_anchor_pilot.json
```

[Script](checks/fixed52_packed_anchor_pilot.py) · [exact output](checks/fixed52_packed_anchor_pilot.json). Inputs verified by Git blob hashes on exact fetched bytes. Two runs here gave byte-identical results. SHA256 script `66b063a5151036f866b80a9aba7e9fcb09a28747f638050167c46d4166803db9`, output `797934a9f848cd9fe1123d857ea3ca7e92b85af2560f60aa8f18cf2ade2e8702`. Lean not installed in this Lead execution environment; no native replay. This record is indexed from the existing O5 checkpoint, roadmap and handoff.


## December 30 — completion and continuation

[Assistant completion](../zero-modes-claude-anchor-20261229/ANCHOR_MOMENT_AND_FIRST_SOURCE_IDENTITIES_2026_12_29.md) (L) at `4368e385c064cd2cd45e8083262407d64f3882e4`: all four requested items proved, choosing 256 stored blocks rather than cubes; measured 243 s and 1.3 GB own memory. Six global degree-one identities, not yet original rowPair binding. [Lead Casimir/Ward continuation](FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md) A+C: 18 low-degree mass/tau/y predictions and 32 beta dependencies on mass; proof of existence remains open.
