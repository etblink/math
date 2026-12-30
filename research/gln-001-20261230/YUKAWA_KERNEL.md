# GLN-001 II · The Yukawa kernel at a fixed configuration

**December 30, 2026 Pacific. Research evidence A + C.** Follow-up to the [isospectral pair](README.md) at `5351bed2e1c2fcb27f4a13655a0f3d80a87a55ee`, on the same isolated branch. The application below is our own calculation. It relies on no external Lean result.

For the original normalized fermionic seed $w$ and finite Hermitian Yukawa matrix $Y(X)$ define

$$
p(X)=\|P_{\ker Y(X)}w\|^2.
$$

We find a uniform lower bound $p(X)\geq 254/21021$ (about 1.2083%). For the particular diagonal family the number is the *exact* squared weight in its joint kernel. It is only a lower bound for individual configurations. We have no proof it is optimal as a pointwise bound.

| Diagonal | Actual $p(X)$ | Upper bound using moments through order 12 | Possible weight for a different vector with the same moments |
|---|---:|---:|---:|
| (1,10,12) | 3.74989% | 30.74892% | 0 |
| (2,4,15) | 5.20246% | 30.72546% | 0 |

The two fields have the same eigenvalues with multiplicity. Each alternative vector uses the **same operator** as its row and matches all orders 0 through 12. It need not satisfy the seed invariance equations. This is a limitation of scalar spectral data alone. The original seed is fixed throughout the positive result.

The full physical Hamiltonian $H_0$ also has kinetic and bosonic terms. A vector in a pointwise fermion kernel provides no domain, derivative, decay or charge cancellation estimate for it. No normalizable BFSS zero mode follows.

## 1. What transferred from Gaussian Foundations

All external paths here refer to [constantterm/gln at 2e2c0bfdd88e](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations). This is a source-level reading of selected declarations and dependencies. It is neither a full build nor a semantic audit of the release.

### Separating observations and taking the quotient

- [Theta/Defs](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/Defs.lean#L19-L41) uses Taylor matrices, sections and evaluations on marked lines. [Theta.IsTheta](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/ThetaCode.lean#L128-L146) packages a family on idèle classes, level invariance, uniform control, a height bound and prime congruences. The companion [Integers.Theta](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Statement/Codes.lean#L33-L40) is a real-parameter family. Interpreting the name as a Gaussian heat kernel for a Schrödinger operator would bypass the actual definitions.
- [Bubble comparison](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/Bubble/Main.lean#L104) and [marksSeparate](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/Marks/Main.lean#L69) enter [Theta.exists_code](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/Main.lean#L16-L23). [exists_faithful](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/FaithfulCodes.lean#L103-L127) uses local separation, a finite subcover, and the identity for the distance of averaged objects. The nonnegative component distances cannot cancel. [IsTheta.exists_code](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/FaithfulCodes.lean#L53-L75) quotients by zero-position translations fixing the family at **every** input. [Code.Faithful](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Defs/Code.lean#L36-L39) is a stabilizer condition. [Faithful.injective](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/CodesAndCurves/Translation.lean#L134-L178) needs additional structure to convert that condition to point separation. It uses translation invariance of distance and height control to get equality of positions from equality of values.
- Our adaptation asks what survives all tests in a specified family. The three diagonal generators can be tested together by the nonnegative sum of their squared norms. Zero of that sum certifies a common kernel. Extending the test family to all 27 directions changes the answer, as shown below.

### Positivity and the actual zeta route

- [GaussianFoundations.codesGiveWeil](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Orbits/Main.lean#L7-L17) takes the faithful code through a curve using injectivity, then uses the graph assumptions. [IsBump.weil and weilInequality](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Orbits/Theorems.lean#L16-L36) pass from crossing estimates to a prime bound. The [correlation](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Orbits/Integrals.lean#L47-L68) integrates $e^{\mathrm{pos}(s)}\psi(s)\psi(su)$. For $\psi\geq 0$ the integrand is nonnegative. The [full requirement](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Defs/Code.lean#L41-L49) also asks for localized support, positive and balanced integrals, and a quantitative upper estimate. Positivity alone cannot supply that estimate.
- [Theta.weilBound](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/Main.lean#L33-L49) uses level control, independence of primes and the code-to-Weil implication. [weilBound_of_flows](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/WeilInequality.lean#L9-L51) constructs a weighted autocorrelation near a character's identity. The resulting [WeilBound](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Hecke/Defs.lean#L11-L15) includes an error bounded above by a constant times the exponential of half the position. [WeilBound.residue_eq_zero](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Hecke/WeilInequality.lean#L129-L135) chooses support so the real part of a Mellin factor is positive, then uses convergence and analytic information to force residue vanishing. [WeilBound.zeta](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Hecke/Main.lean#L16-L18) specializes the rational case through the trivial character. The [assembly](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Assembly/RiemannHypothesis.lean#L12-L19) and [final theorem](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean#L7-L11) identify the direction of use.
- A related but distinct [Fejér construction](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Hecke/AverageLowerBound.lean#L8-L33) convolves a function with itself and exploits a real Fourier transform to obtain a nonnegative square. The [profile energy](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Zeros/Energy.lean#L24-L44) has lattice, shift and convolution laws. [Energy.riesz](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Zeros/Riesz.lean#L104-L110) requires additive and monotone tests to reconstruct a local measure. None identifies a physical BFSS spectral measure. In particular [Curve.hasZeros](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Zeros/Main.lean#L126-L129) takes RH as an **input**. It cannot independently establish RH by running that implication backwards.

For comparison, for self-adjoint $H$ the normalized time average applied to a unit vector $t$ gives

$$
\left\|T^{-1}\int_0^T e^{isH}t\,ds\right\|^2
=\int \operatorname{sinc}^2(TE/2)\,d\mu_t(E)
\longrightarrow \mu_t(\{0\}),
$$

where $\operatorname{sinc}(u)=\sin(u)/u$ with value one at zero. This follows by spectral calculus and dominated convergence. At finite T the positive filter gives an **upper** bound for the atom. Without a bound on the contribution from nonzero energies it does not certify a positive lower bound. For example a unit mass at a sufficiently small positive energy gives a value arbitrarily near one at any fixed T. The same issue affects the [previous resolvent test](../multiplets-20261227/MIXED_TYPE_INTEGRATION_2026_12_29.md#L199). In the finite field calculation we can get an exact projection instead.

## 2. A witness in the original packed coordinates

Take $K=\sqrt{2}Y$ and restrict to $X_{8,0}=a$, $X_{7,1}=b$, $X_{0,2}=c$ with all other coordinates zero. Let $w_0$ be the unnormalized integer seed, $\|w_0\|^2=8072064$. [packed_witness.py](packed_witness.py) constructs an integer vector $v$ with 5,150 nonzero entries. The [receipt](packed_witness.json) gives

$$
K_{8,0}v=K_{7,1}v=K_{0,2}v=0,\qquad
\|v\|^2=351129600,\qquad \langle w_0,v\rangle=5852160.
$$

The [sparse witness](integer_vector.json) records ordered pairs of occupation mask and integer coefficient. The [standalone check](verify_vector.py) reads only that vector and the two pinned Lean tables, and folds the right-hand bit flip into a constant sign. It neither constructs pairings nor reads the compression archive.

The construction script uses archived local phase data to **find** the vector. To **test** it, the script reads the literal seed blocks and gamma tables using the pinned [original_data decoder](check.py), computes the signs of the two successive Majorana actions, and sums all 16 terms for each axis on occupation masks. It uses neither the representative weights nor the fitted moment formulas in this check. It measures squared residuals $(0,0,0)$. Adding the basis vector at mask 1 changes them to $(0,4,4)$. The exact bound is just Cauchy–Schwarz,

$$
p(X)\geq \frac{5852160^2}{8072064\cdot351129600}=\frac{254}{21021}.
$$

**Extension to all real configurations (A).** The [local commutators](../zero-modes-claude-ward-20261230/lean/GramAction.lean#L303-L331) express differentiation along a row or column plane rotation as a commutator with a fixed skew-Hermitian generator. The [literal binding and seed equations](../zero-modes-claude-ward-20261230/lean/LiteralGenerators.lean#L135-L244) give the corresponding operator and annihilation of the seed. In finite dimension, differentiating $e^{-tG}K(R(t)X)e^{tG}$ gives zero whenever the derivative of the rotated field is $[G,K(R(t)X)]$. Thus conjugation transports the kernel while fixing the seed. A real singular value decomposition reduces a $9\times3$ matrix to the displayed diagonal, allowing signed entries and correcting spatial orientation on unused rows. Proper rotations are products of plane rotations. This argument includes degeneracies and does not assume continuity of a kernel projection as rank changes.

**Why the witness must depend on orientation.** There is no nonzero vector killed by all 27 coefficients. In the [Casimir and Ward conventions](../zero-modes-20261223/FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md), write $M_{ia}=G_i\otimes E_a$. Commutators with equal i span the colour generators since $G_i^2=I$ and the $[E_a,E_b]$ span the colour algebra. For $i\ne j$, summing $[M_{ia},M_{ja}]$ over a gives $-4G_iG_j\otimes I$ because $\sum_a E_a^2=-2I$. The CAR bilinear commutator transfers these relations up to nonzero constants. A common null vector would therefore also be annihilated by every colour and rotation generator. The [Casimir identity](../zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md) would then give $1440v=0$. The bound is pointwise and does not construct a smooth choice of vectors.

## 3. Why this is the exact joint weight on the three axes

Use the [eight-triangle reduction](../zero-modes-20261223/FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md). A sector with m negative and p positive active factors carries the sum of copies of

$$
B=2\begin{pmatrix}0&c&b\\c&0&a\\b&a&0\end{pmatrix}
$$

with the indicated signs. Identify negative factors with the dual of $V=\mathbb C^3$. For symmetric generators, the dual infinitesimal action is $-B^T=-B$. The three off-diagonal symmetric generators generate $\mathfrak{sl}_3$ over the complex numbers. Commuting two sharing one index gives a skew off-diagonal generator, and then commuting matching symmetric and skew generators gives diagonal differences. Thus a common null vector is an invariant tensor for this Lie algebra.

In seed-supported sectors the unbalanced types, up to reversal, are $(0,4),(0,8),(2,4)$. Their differences are not divisible by three. Invariance under the two traceless diagonal generators would require the three signed label counts to agree, which is impossible. In balanced type $(m,m)$ the invariants identify with endomorphisms of $V^{\otimes m}$ commuting with the Lie action. The scalar generator acts by a scalar, so passing to $\mathfrak{gl}_3$ leaves the commutant unchanged. By [Schur–Weyl duality, Theorem 27.3(i)](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=148), permutation operators span it. In tensor coordinates these are products of delta pairings. This completeness step is required for equality, **not** for the direct lower bound.

[projection.py](projection.py) computes the Gram matrix of those tensors from intersecting their supports and projects each representative by rational elimination. It checks the three generator actions on every pairing, and includes a wrong-sign control. Overall sign reversal and like-sign permutations leave the joint projection norm unchanged.

| m | Permutations | Rank | Contribution to squared weight |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 43/21021 |
| 1 | 1 | 1 | 16/21021 |
| 2 | 2 | 2 | 37/14112 |
| 3 | 6 | 6 | 4717/5045040 |
| 4 | 24 | 23 | 19237/3363360 |

The sum equals the packed witness bound exactly. In particular the rank loss at four pairs is real. Treating all 24 pairing tensors as independent would give an invalid inverse.

## 4. Exact zero weights at the two points

For a fixed triple the eigenvalues of B are roots $r,s,t$ of $z^3-4(a^2+b^2+c^2)z-16abc$. Each possible eigenvalue of the sector sum has the form $ir+js+kt$ for signed counts. The script enumerates the differences of two count triples of sizes p and m. It multiplies the linear factors for the nonconstant count triples, dropping $i=j=k$ since $r+s+t=0$. Relations for the roots reduce the product to a polynomial P with integer coefficients. We check $P(0)\ne0$ for each sector at both points. This particular construction may need modification at resonances.

An independent test of the resulting projection for **each** input vector b avoids any dependence on completeness of the list of factors. Form $q(z)=(P(z)-P(0))/z$ and $u=P(0)b+Kq(K)b$. The verifier checks $Ku=0$ in integer coordinates. Since $b-u/P(0)$ lies in the range of the symmetric matrix K, $u/P(0)$ must be the orthogonal kernel projection. We also verify $\|u\|^2=P(0)\langle b,u\rangle$. Summing with the 18 representative weights gives the [exact fractions and sector breakdown](projection.json). This calculation depends on the earlier compression certificate. The separate packed calculation in §2 verifies the common lower bound without using this polynomial projection.

## 5. A reconstruction obstruction even with twelve moments

For each diagonal take the archived moments $a_j=\langle w,Y^{2j}w\rangle$, $0\leq j\leq6$. The [prior receipt](receipt.json) contains the positive orders. Odd moments vanish by the seed symmetry under a proper spatial rotation sending the columns to their negatives. Two separate tests explain the limits of these data.

**Positivity bound.** The Gram matrix $G_{ij}=a_{i+j}$ for $0\leq i,j\leq3$ satisfies $G-p(X)e_0e_0^T\succeq0$. Its Schur complement at index zero yields the upper bounds above. As a separate moment check, the script chooses $a_7$ so the last pivot of $J_{ij}=a_{i+j+1}$ is one and verifies positivity of both G and J. Under the inner product G the operator $G^{-1}J$ is positive definite and maps the first three basis vectors to their successors. Its spectral measure at $e_0$ reproduces $a_0,\ldots,a_6$ by splitting each power between the two sides of the inner product, yet has no zero mass.

**Same operator control.** The following stronger check keeps the exact finite Y spectrum. For both triples the cubic is $z^3-980z-1920$. All three roots are distinct, nonzero and real. The monic integer cubic has no integer root, hence it is irreducible over the rationals. No two roots can have a rational ratio. Otherwise the third would also be a rational multiple of the first, and the sum of squares and product would make its square and cube rational, forcing a rational root.

For integers $a\ge b\ge0$, $a>0$, $a+b\le8$, put equal probability on

$$
\pm(a r_i-b r_j)/\sqrt{2},\qquad i\ne j,
$$

counting repetitions. All these values occur in Y by using $a$ positive factors, $b$ negative factors and zero blocks for the rest, or reversing signs. None is zero. The mixture has zero odd moments. Its even moment of order n is

$$
\frac{\sum_{k=0}^n {n\choose k}a^k(-b)^{n-k}(P_kP_{n-k}-P_n)}{6\cdot2^{n/2}},
\qquad P_k=\sum_i r_i^k.
$$

Use $P_0=3,P_1=0,P_2=1960$ and $P_k=980P_{k-2}+1920P_{k-3}$. A floating-point linear program suggested seven pairs for each configuration. [matching_moments.py](matching_moments.py) solves those systems again over the rationals and verifies strict positivity, normalization and every even-moment equation. [Exact weights](matching_moments.json) are included. A unit vector realizing the distribution exists by taking one normalized eigenvector per distinct energy, with amplitude the square root of its combined mass. It is deliberately free of the invariant-seed constraint. There is no contradiction with the earlier recovery of the configuration from moments for a **known** seed.

## 6. Reproduction and handoff

From the repository root, Python 3.10+ with the standard library and assertions enabled suffices. No external repository, Lean build or optimizer is needed for replay.

```sh
set -e
d=research/gln-001-20261230
python -I "$d/verify_vector.py"
for name in packed_witness projection matching_moments
do
  python -I "$d/$name.py" > "/tmp/gln-001-$name.json"
  cmp "/tmp/gln-001-$name.json" "$d/$name.json"
done
```

All three receipt-producing scripts reproduced the saved outputs byte for byte on a second run. No new Lean proof, axiom report, workflow or qualification. The new numerical percentages are rounded from exact fractions, with upper bounds rounded upward. Research status remains A + C. The packed sign and axis conventions and the original seed identification remain source-level dependencies.

**Decision for December 30.** Preserve the joint witness as a small target independent of the full O5 computation. The three-axis residual checks, the norm and the overlap alone suffice for the diagonal lower bound. Keep the two alternative moment distributions as regression tests for claims about reconstructing a spectral atom. Do not replace the literal FIXED52 program with a fibre argument. PE-EXIST and KN-O5-NATIVE remain open. No change to the Assistant's assignment or to main.
