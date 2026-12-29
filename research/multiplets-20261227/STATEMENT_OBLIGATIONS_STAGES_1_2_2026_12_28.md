# Even multiplet labels: proposed precise obligations for stages 1–2

2026-12-28 Pacific. Incoming Mathematics Project Lead (ChatGPT), appointed by the owner. Baseline `05e302ec0b0ff86bf55dc306370a91f0621137c7`. **Statement/design proposal only.** No new Lean proof, replay, qualification, CI dispatch, or approval request for a gate. This makes the two intermediate targets in the [December 28 plan](FORMALIZATION_PLAN_EVEN_LABELS_2026_12_28.md) explicit for outside reading. The [corrected proof](EVEN_LABELS_PROOF_2026_12_28.md) remains A.

## Common source and conventions

Use exactly the original paired relative SU(2) model, as in RIS1/EPW1/SEC1/DPO1. Write `M = pairedAlgebraData`, `Gd = pairedGaugeData`, `P₀ = Gd.physicalSpace`, and `H₀ = originalMinimalPhysicalNormalizedHamiltonian M Gd`. The 16 self-adjoint closed original charges `Qβ` have common square `H₀`; their smooth-core actions are `M.charge β`. The norm below is the physical L² norm (via `coreToL2`). No extension from a frozen or deformed operator.

Let `x : Boson 2`, `r = ‖x‖`, `V = PotentialCalc.V`, `G = V/(√2 r)` on r > 0. Let `Z(x) = AnchorLevels.Zp (r⁻¹ • x)` for r>0, the literal degree-zero filtered seed (bind by linearity of `FieldPowers.Y` and `Trial.Data.unit`), and use the original trial `f_{τ,L}(x) = Invariance.Ψ τ L x = exp(iτr) χ(r/L) exp(−G) Z(x)`. Use `Cutoff.χ` exactly; it vanishes outside [1/2,4] and equals one on [1,3]. All products below extend by zero near the origin via the cutoff. No smoothness assertion about the bare normalized matrices at zero.

For r > 0 define `Nβ(x) = Σ_{i,A} x_{iA} (γ^i θ^A)_β / r`, using the source gamma and theta matrices, with the sign and scaling checked against the literal derivative coefficient of `M.charge β`. Their proposed exact identities are self-adjointness, the anticommutator `Nα Nβ + Nβ Nα = δαβ Id`, gauge covariance (equivariance as fibre endomorphisms), and charge-index rotation covariance. Consequently `‖Nβ v‖ = ‖v‖/√2`. Do not use a numerical matrix check as a substitute for the original-source identity.

Use the SEC1 coordinate convention: `z=e8+i e7`, `w=e6+i e5` in the complexified spatial standard representation. `X=xxᵀ`, extended complex bilinearly in contractions, and `h_m=(zᵀXz)^m`. A formal covariance/sign check against `rot M` is required before using these as positive-weight coordinates.

## S1 — simultaneous first-order approximation

**S1a (pointwise target).** For every fixed finite word W in the N's (empty word allowed, product in the written order), every β, there exists C ≥ 0 such that for every x with r > 0,

    ‖Bβ(x) W(x) Z(x)‖ ≤ C V(x)/r²,
    Bβ(x) = i Σ_{i,A}(γ^iθ^A)_β ∂_{iA}G(x) + potβ(x).

Here `potβ` is the literal zeroth-order term of `M.charge β`; the displayed expression presupposes the source sign check above. This is the first-order cancellation lemma; the constant may depend on W. Prove the zero value and zero first derivative on every unit rank-one point. At `p=n⊗q`, use the actual lowest-level equation to annihilate `(iθ^b−γ^n θ^c)α W(p) Z(p)` for a positively oriented orthonormal colour frame (q,b,c). Include the sign-sensitive chain from `AnchorLevels` to arbitrary n,q,b,c. A negative control reverses this sign. A quadratic Taylor remainder, or a polynomial difference bound, then combines with `RankOne.rank_one`. The derivative formula at p is first-order, not an equality at arbitrary displacement.

**S1b (core and norm target).** For all natural m,d, τ ≥ 0, δ > 0 and R > 0 there exist one L ≥ R with L > 0 and one original trial f=`Ψ τ L` such that f, h_m f and all W h_m f for words of length ≤ d+1 are physical smooth core functions, `u=h_m f≠0` in L², and simultaneously for every word W of length ≤ d and all 16 β,

    ‖Qβ(Wu) − τ Nβ W u‖ ≤ δ ‖u‖.

Here the right hand N is pointwise multiplication, with its cutoff product also identified in the physical core. The same L and f must work for the finite collection; constants need not be uniform in m,d,τ. In particular d=1 supplies the two charge estimates needed below. Use the actual cofinal good shell indices j with L=2^(j+3), `Exponent.good_shell/upper/lower`, and `Estimate.lower` after transporting the two coordinate axes. It is enough to prove a C/L bound for these j beyond a fixed threshold. The donor `FarTrial.far` alone supplies a second-order residual, not this first-order assertion.

**S1c (useful unspecialized bound for S2).** For a fixed finite collection of homogeneous scalar polynomials p_a of the same nonnegative degree k, and fixed words W_a, set `A(x)=Σ_a p_a(x) W_a(x)`. For all sufficiently large good L (cofinal family above), every β,

    ‖Qβ(Af) − τ Nβ Af‖ ≤ C L^(k−1) ‖f‖,

provided each product defines a physical core function (prove for the gauge-invariant p_a in S2). The same bound holds with A replaced by the words prefixed by one Nγ, since they have the same degree. This is an upper estimate; it makes no claim that Af is nonzero. It follows from S1a, the product rule, homogeneous derivative estimates away from zero, and the same weighted shell estimate as S1b. It is proposed as a shared intermediate lemma so S2 does not need to divide by a different trial norm prematurely.

## S2 — the actual rotation type (2m,1,0,0), m ≥ 1

Define the explicit homogeneous matrix multiplier of degree 2m on r>0,

    A_m(x) = Σ_{j,α,β} Alt(γ^j γ^z γ^w)_{αβ}
                    Nα(x)Nβ(x) (zᵀ X z)^(m−1) (zᵀ X)_j,

where Alt means full alternating average of the three gamma factors (1/6 times signed sum). This is precisely the plan's expression after the indicated change of axes. Fix the coefficient ordering in the source, including transpose and gamma convention. Let Φ_m=A_m f.

**S2a (nonzero and relative norm).** The gauge-invariant multiplier produces a physical smooth core function. For each m≥1 prove a c_m>0 and threshold L_m such that for all sufficiently large good L,

    ‖Φ_m‖ ≥ c_m L^(2m) ‖f‖ > 0.

A floating check on an abstract 256-dimensional light module does not prove this bound or identify the literal Z. First show `A_m(anchorRay) Z(anchorRay) ≠ 0` exactly, using a source-bound coefficient or a source-checked representation argument. At the anchor the scalar zᵀXz is 1, so the claim is independent of m. Then use continuity and a finite family of spatial rotations to obtain a uniform lower bound on the sum of squared norms of the rotated, normalized multiplier applied to Z on the compact unit rank-one locus. Gauge covariance and transitivity in colour and spatial direction are needed. This sum remains bounded below near that locus. A possible quantitative version is a lower bound a−b G/r³ for the sum, with a>0, after dividing Φ by r^(2m) and removing the scalar cutoff and exponential. This uses the squared distance estimate in RankOne and compactness (choose b large enough off the neighbourhood). On shell j+3 the cutoff is one. Integrate with `Exponent.lower` and compare with `Exponent.upper` for f; use rotation invariance of f and measure to pass from the finite sum back to the original Φ. This route is proposed, not established. Pointwise nonvanishing alone does not control the norm as L tends to infinity.

**S2b (type and domain).** Put J=`rot M`. For each m≥1 the nonzero Φ_m obeys all:
- J 8 7 Φ_m = (2m) Φ_m and J 6 5 Φ_m = Φ_m.
- (J 8 k + i J 7 k)Φ_m = 0 for k outside {8,7}.
- (J 6 k + i J 5 k)Φ_m = 0 for k outside {8,7,6,5}.
- J i j Φ_m = 0 for i,j outside {8,7,6,5}.

These are the proposed highest-weight equations for (2m,1,0,0) in the existing generator convention. Check with a finite standard-representation model, using multilinearity, alternation, a null isotropic flag z,w and covariance of N. Prove finite-dimensionality of its full generator orbit. Do not simply apply `OddLevel.HW`: that predicate forces the entire transverse rotation algebra to annihilate the vector, hence would force the second weight to be zero.

Define K_{2m,1} in P₀ as the L² closure of the sum of generator-cyclic modules of *all* invariant smooth-core vectors satisfying these equations with finite-dimensional cyclic span. Require an exact nonzero reference, finite generator/group orbit equivalence, irreducibility and comparison with the closed span of all equivalent finite-dimensional paired rotation subrepresentations. Use SEC1's relation transfer and orbit closure with a new top-weight argument, or a compatible independently stated equivalent construction. The representation-theoretic identification with the conventional Spin(9) type, if left on paper, must be explicit. The isotypic projection P_{2m,1} must be self-adjoint/idempotent, have range exactly K_{2m,1}, and commute with H₀ on its domain. Defining a compression without the reducing-property proof is insufficient.

**S2c (spectrum as set).** Using S1c with A=A_m and N_0 A_m and S2a, for every E≥0 and δ>0 choose τ=√(2E) and large good L so, with u=Φ_m and g=τN_0Φ_m,

    u,g ∈ Dom Q_0,  u ∈ K_{2m,1},  u≠0,
    ‖Q_0 u−g‖ ≤ δ ‖u‖,
    ‖Q_0 g−E u‖ ≤ δ ‖u‖.

The second uses N_0²=Id/2 exactly and the bound on the prefixed words; for E=0 take g=0. The auxiliary g need not lie in the sector. Apply EPW1's `Reducing.not_regular` directly. The charge-domain witnesses and square identity bind via `PartialWaves.charge_core` and `square_points`; the reducing projection and nonnegativity give the converse exclusion and self-adjoint part via `regular_part` and the existing spectrum interface. Conclude

    spectrumSet (part H₀ P_{2m,1} ...) = {ζ : ℂ | ζ.im=0 ∧ 0≤ζ.re}.

Do not demand a second-order residual in L². This route does not assert that the trial is a bound state, that its spectrum is continuous, or that it gives a zero mode. No statement about label 0 follows from S2.

## Reuse and distinction from earlier theorems

| Donor | Already provides | Still to do |
|---|---|---|
| [RIS1](../invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md), `Trial`, `RankOne`, `AnchorLevels`, `Transport`, `Exponent`, `Invariance` | Literal filtered seed, rank-one approximation, cofinal shell integration, source core, invariant spectrum | First-order cancellation after all fixed N words; actual source coefficient binding |
| [EPW1](../partial-waves-20261226/EPW1_GREEN_2026_12_26.md), `Estimate.lower`, `Reducing.not_regular` | Polynomial norm estimates and two-charge spectral criterion | Norm lower bound for new matrix multiplier; use generic criterion directly |
| [SEC1](../rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md), `Sector`, `TopSpan`, `OrbitSpan`, `OddLevel`, `RotationSector` | Scalar first-weight sectors, group relation and projection infrastructure | Nonzero second-weight equations, general orbit and range identification, reducing property |
| [DPO1](DPO1_GREEN_2026_12_28.md) | A positive discrete sector K⁺, its complement's spectrum as a set, uniform odd bound | No theorem here identifies the individual even multiplet label; use separate analytical isolation in the [multiplet note](MULTIPLET_LABELS_2026_12_28.md) until separately verified |

All donors read at the baseline. Named direct declarations additionally compared in `Trial.lean`, `Exponent.lean`, `FarTrial.lean`, `Reducing.lean`, `Sector.lean`, `OddLevel.lean`, `TopSpan.lean`, `OrbitSpan.lean`, `RotationSector.lean`, `Invariance.lean`, `AnchorLevels.lean` and `Estimate.lean`. No build or replays executed here. The donor status derives from the existing receipts, not this reading.

## Outside reading request

Read this proposal and the corresponding source declarations at the pinned revision. Try to break S1a–c and S2a–c. In particular:
1. Check the normalization, signs, common-shell quantifiers, multiplying by x-dependent matrix words, and the zeros of the first derivative.
2. Check the proposed norm lower-bound logic, including the need for a literal anchor coefficient and the complex linear combination in A_m. Identify exactly where the earlier 256-dimensional numerical test stops.
3. Check all highest-weight equations against generator signs and identify any missing root equations or finite-orbit/whole-sector hypotheses. Is the projection reducing on the original domain?
4. Compare S2c with the actual argument of `Reducing.not_regular`. Check τ²/2, E=0, and the fact that g need not lie in the sector.
5. Identify any statement weaker or stronger than the December 28 plan. Distinguish actual Lean declarations from proposed mathematics and standard paper arguments. State the files opened, whether Lean was run, and any independent checks.

No gate contract is proposed. Stage 3 (functional calculus, residual spin action, individual multiplet labels including zero) remains a separate, unestimated obligation. Before committing to that expensive stage, reassess its incremental mathematical value alongside FIXED52 O5 and the wider truth-first charter.
