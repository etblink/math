# GLN-001 · What spectral data determine about the FIXED52 seed

**December 30, 2026 Pacific · Independent research branch · A + C.** The eigenvalues of the diagonal Yukawa operator, even with multiplicity, lose information needed for FIXED52. One additional scalar, the fourth moment in the prescribed seed, recovers the missing invariant. The two positive triples below give an exact regression test. This concerns the finite fermionic operator at a fixed configuration. It says nothing about isospectrality of the full differential Hamiltonian.

**Follow-up.** [Exact weight in the diagonal Yukawa kernel](YUKAWA_KERNEL.md) gives the common witness, two pointwise projections, the Gaussian Foundations source trail and a counterexample to recovery from twelve moments.

**Regularity follow-up.** [Smooth Yukawa kernel fields and the kinetic obstruction](SMOOTH_KERNEL.md) records the degree-216 polynomial construction, the rank jump and a no-go bound for pointwise kernel trials in the weighted existence criterion.

## Question and origin

The starting point is the [pinned GL(n) challenge](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L19942-L19965). In `GeneralLinearForms.MainStatements₂.Artin.Gives`, the unramified field relates a Satake multiset to unitary eigenvalues. The factor field relates power sums to sums of traces. See also [powerSum](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L19680) and the unique-existence clause of [Results.cusp_forms_equiv_irreducible_representations](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L37650-L37656).

We asked a narrower question in our own model. Can all traces of powers of a single diagonal field replace its scalar moments in a *specified vector*? The following answer uses only the BFSS reduction. It neither uses nor challenges the arithmetic theorem. The different types of data matter. A trace adds over all eigenspaces with multiplicity. A vector moment weights each eigenvalue by the squared norm of the seed projected onto its eigenspace.

## An exact obstruction and a repair

Use the [eight-triangle reduction](../zero-modes-20261223/FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md) at `etblink/math` baseline `e1fadc3892cc93bf84995b663ea5e74ed3b61565`. Take coordinates $X_{8,0}=a, X_{7,1}=b, X_{0,2}=c$, all others zero. Write $s=a^2+b^2+c^2$, $u=a^2b^2+a^2c^2+b^2c^2$, $v=(abc)^2$. The diagonal field $K=\sqrt{2}Y$ is the sum over eight tensor factors. On a single eight-state factor the blocks are zero, $B$, $-B$, zero, with

$$
B=2\begin{pmatrix}0&c&b\\c&0&a\\b&a&0\end{pmatrix},\qquad
\det(zI-B)=z^3-4sz-16abc.
$$

Thus equality of $s,abc$ gives identical spectra on every occupation block, hence on the full tensor product, by adding local eigenvalues with multiplicities. Changing the sign of $abc$ merely swaps the two nonzero blocks at the level of eigenvalue multisets. The full spectrum therefore depends only on $s,v$.

| Diagonal | s | u | v | Seed second moment of Y | Seed fourth moment of Y |
|---|---:|---:|---:|---:|---:|
| (1, 10, 12) | 245 | 14644 | 14400 | 19600/3 | 3551934176/33 |
| (2, 4, 15) | 245 | 4564 | 14400 | 19600/3 | 3111397856/33 |

Both triples have distinct positive entries and the same local cubic $z^3-980z-1920$. Yet for the normalized original seed $w$, [FCP.LowRecords.form_two](../zero-modes-claude-ward-20261230/lean/LowRecords.lean#L109-L115) (L) gives

$$
m_4=\|Y^2w\|^2=\frac{48512}{33}s^2+\frac{14568}{11}u.
$$

The difference is $146845440/11$. Consequently no function of the entire eigenvalue multiset of K alone computes this seed observable on all diagonals. The first even order that separates these two inputs is four. The distinction persists for every even order tested through twelve. We make no claim that every representation invariant, or traces involving additional operators, fail.

**Recovering the missing datum.** Put $T_j=2^{-24}\operatorname{Tr}(K^j)$ on the full fermion space. These traces include all occupations, including those outside the support of the seed. On one factor the odd normalized traces vanish. The cubic identity gives even traces $b_2=2s, b_4=8s^2, b_6=32s^3+192v$, since for positive even j the local normalized trace is $\operatorname{Tr}(B^j)/4$. The multinomial expansion factors under normalized trace. In particular

$$
T_6=8b_6+15\cdot8\cdot7 b_4 b_2+90\binom{8}{3}b_2^3
=54016s^3+1536v.
$$

Similarly $T_2=16s$ and $T_4=736s^2$. Hence $T_2,T_6,m_4$ recover

$$
s=T_2/16,\qquad v=(T_6-54016s^3)/1536,\qquad
u=\frac{11}{14568}\left(m_4-\frac{48512}{33}s^2\right).
$$

This also proves the converse for the full spectrum. Two diagonals are isospectral for K exactly when their $s,v$ agree. Adding the fourth seed moment determines the unordered squared singular values as the roots of $z^3-sz^2+uz-v$, including repeated or zero roots. One extra scalar is sufficient and zero extra scalars cannot suffice. Among even seed moments through degree four, the second alone contributes no new information since $m_2=80s/3$.

By the earlier rotation and colour invariance argument these three invariants determine invariant scalar moments on the diagonal. The formulas **do not** supply missing coefficients of higher polynomials. Conversely, using the earlier A+C formula for $m_6$, the three seed moments $m_2,m_4,m_6$ recover $s,u,v$ successively since the coefficients of the new variables are $80/3,14568/11,24868000/91$. This latter direction presupposes the sixth-moment identity, so using it to certify that same identity would be circular. No inference is made about derivative or other insertion families.

## Reproduction

Run in the repository root with Python 3.10+ and the standard library.

```sh
python -I research/gln-001-20261230/check.py > /tmp/gln-001.json
cmp /tmp/gln-001.json research/gln-001-20261230/receipt.json
```

[Script](check.py) and [exact output](receipt.json) ran twice with byte-identical output on Python 3.12.16. The script checks two SHA-256 file digests and two original Lean Git blob IDs. It uses integer and rational arithmetic throughout.

- For both new triples, recompute the second and fourth seed moments directly from 19,136 original signed seed entries and 48 unpaired terms, applying each pair right-to-left. No triangle permutations, fitted polynomials or phase-gauge tables enter this evaluator. All four comparisons with the tensor method agree.
- Independently of the unpaired action, apply signed ternary digit moves to the 18 archived representatives. All 12 moment values at the two triples agree with the archived polynomials. This calculation takes the compressed vectors and weights as inputs. It does not reprove their construction. Both calculations share the convention for K and the normalization.
- Compute the full normalized traces by local matrix multiplication and eight binomial convolutions. Verify the inverse formulas at both triples and at all ten archived configurations, using stored fourth moments for the latter. The proof for all real triples is the algebra above, conditional on the earlier block reduction and seed identity.
- The pair itself is a negative control. A shortcut using the eigenvalues alone must give one common answer and will fail at least one of the two fourth moments.

## Five external results checked

Pinned release [constantterm/gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) at `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`. All five names occur in [comparator.json](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/comparator.json). The challenge supplies statement specifications. [Results.All](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/All.lean) imports the solution. [Sutherland's verification record](https://math.mit.edu/~drew/gln/) at 15:24 UTC on December 30 reports six passes and two without a verdict. This review checks selected statements and proof paths, without rebuilding the release, auditing all dependencies, or endorsing each classical interpretation. No external lemma is used as a premise.

| Declaration under Results | Source route checked | BFSS disposition |
|---|---|---|
| [ramanujan_selberg](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L127-L130) | [LapFn and glLaplacian](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L4231-L4235) feed [Laplace](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L4274-L4275). [Eigen.result](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/AutomorphicForms/Eigenforms/Main.lean) uses [glue](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/AutomorphicForms/Eigenforms/Assembly.lean). Its last Laplace component comes from E.1.maass. [s_casimir](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/AutomorphicForms/Eigenforms/CasimirEigenvalue.lean) separately transports a Capelli calculation in the over-field argument. | The lower bound $(n^3-n)/24$ applies to GL cusp eigenfunctions. For $n=2$ it is $1/4$. No identification with the physical charge square or its domain. A positive uniform bound on the full positive BFSS spectrum would contradict RIS1. A bound only on point eigenvalues would not do so. The [existing CAR Casimir proof](../zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md) uses different generators. |
| [grandRiemann](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L291) | Packages two statements. In the [standard and pairs proof](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L132-L137) the classical Mathlib RH conjunct uses [GaussianFoundations.Main.riemann](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean), then [Join.weilBound](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Assembly/RiemannHypothesis.lean) over the rationals and the zeta consequence. The [general assembly](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/LFunctions/GrandRiemannHypothesis/Main.lean) is a separate path. | No map here from a zero to a nonzero physical vector. Our [fixed-state resolvent criterion](../multiplets-20261227/MIXED_TYPE_INTEGRATION_2026_12_29.md#L199) requires positive spectral mass at zero for one vector. The displayed route offers no such measure identity. |
| [genericTempered](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Beyond.lean) | [generic_tempered_of_iwahori_fixed](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/ArthurParameters/Ramified/Main.lean) uses decay and a Hecke bound. [The hypotheses](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L37556-L37571) include local groups over completions, genericity, weak containment and an Iwahori vector. | [IsWeaklyIn](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L37528-L37536) approximates matrix coefficients on compact sets. This is insufficient for a normalizable invariant vector in the approximating representation. See the explicit test below. |
| [eigenvalueOneQuarter](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L292) | Joins the [quarter-to-Artin](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L152-L155) and Artin-type results. [Congruence.result](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/AllFields/ClassicalForms/Main.lean) uses s_quarter. The [quarter parameter and implications](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L31050-L31076) involve Hecke data and two-dimensional Galois representations. | An arithmetic eigenform dictionary. The parameter is the square of the place multiplicity divided by four. Subtracting a threshold does not identify spaces, operators, boundary conditions or a physical vector. |
| [cusp_forms_equiv_irreducible_representations](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L157-L168) | Uses the transfer theorems, covers and strong Artin uniqueness. Compare [Represents](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L14104-L14109) with [IsWeaklyAutomorphic](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L15589). | Agreement of specified arithmetic data outside a finite set is a useful question to adapt. For a single BFSS field, even full eigenvalue data lose seed information as shown above. No general Spin(9) classification follows. |

**Weak containment control.** In additive notation take translations of the real line on $L^2(\mathbb R)$ with Lebesgue measure. For a scalar $f$ in the trivial representation take one function $f\,1_{[-R,R]}/\sqrt{2R}$. Its translated coefficient is $|f|^2\max(1-|t|/(2R),0)$, uniformly approaching $|f|^2$ on every compact set. This realizes exactly the approximation pattern. Yet invariance even under unit translation forces equal squared mass on each integer translate of the unit interval. Finite total mass forces zero. This refutes an inference from that approximation pattern alone, independently of the arithmetic hypotheses.

**Other interfaces.** [URep](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L149-L165) requires irreducibility. In [SectorStatements](../rotation-sectors-20261226/lean/SectorStatements.lean#L70-L132) an irreducible model and its closed isotypic span have different roles. The latter can have multiplicities. ClosedInv uses a particular space of group functions and a restricted measure. [normalizedHaar](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L81-L82) selects a measure using epsilon. The desired properties need an existence argument. [Loc.Laws](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L356-L370) lists assumptions on local parameters such as tensor multiplicities and duality. None of these constructs a BFSS intertwiner or proves the seed identities.

## Dated handoff and dependency index

- **A + C, December 30.** The new result is a separation and recovery test on the diagonal. Its positive methodological use is to distinguish traces from a specified vector's spectral data. This is a finite example for relational reconstruction, with no inference to physical ontology. The five external statements give no direct transfer at the checked interfaces. The rest of the library remains outside this conclusion.
- **Dependencies.** [PE-ZMI1](../zero-modes-20261223/ZMI1_GREEN_2026_12_23.md), [PE-RIS1](../invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md) and [PE-SEC1](../rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md) constrain interpretation. [PE-FIXED52-BX](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_GREEN_2026_12_21.md) gives the conditional Q endpoint $66A<25M$. [SharpFixed52.kernel_of_literal_margin](../zero-modes-claude-reduced-20261229/SHARP_HARDY_AND_REDUCED_TRIAL_LEAN_2026_12_29.md) gives $23A<10M$ locally (L). Neither inequality is established here. KN-O5-NATIVE and PE-EXIST remain open.
- **Next use.** Retain the pair when testing a proposed trace shortcut. Require seed spectral weights or an equivalent observable and an independent argument for the remaining moment identities. Continue the existing literal FIXED52 work unchanged. No change to the common roadmap, Lean files, CI, qualification status, or Assistant assignment.
- **Review limits.** The GitHub connector supplied pinned files and the V7 frontier. No full local Git snapshot validation, archive replay, Lean build or fresh axiom report. Any proposed external dependency would require statement and axiom checks at the exact pin before qualification.
