# GLN-001 III — Smooth Yukawa kernel fields and the kinetic obstruction

**December 30, 2026 Pacific. A + C.** Independent Project Lead investigation on the GLN-001 branch, following [the exact joint-kernel witness](YUKAWA_KERNEL.md) at `695639dadf8091a27f7de17eb7444682f320f08d`. BFSS source baseline `e1fadc3892cc93bf84995b663ea5e74ed3b61565`. No new Lean proof or qualification.

The questions are whether we can choose regular kernel-valued trial fields and whether the derivative cost permits the current weighted existence criterion. We obtain an affirmative construction for smooth nonzero *fields* (which may vanish at some configurations), an exact obstruction to continuity of the canonical projection, and a quantitative obstruction to the weighted criterion for the entire pointwise Yukawa-kernel route. The full Hamiltonian's kernel remains open.

## Summary

- The full finite Yukawa kernel has dimension 739,162 in the absence of accidental eigenvalue relations. At the nonzero configuration $(1,1,0)$ it has dimension 3,294,720.
- For the prescribed normalized fermionic seed $w$, the squared weight at zero jumps from $136817/3587584$ along $(1,1,t)$ as nonzero $t$ tends to zero to $705491/4612608$ at $t=0$. These fractions concern $Y(X)$, not the full Hamiltonian.
- An invariant polynomial of degree 216 gives a globally smooth equivariant kernel-valued field when evaluated at the literal operator and applied to $w$. Its Gaussian-damped version is nonzero and Schwartz. The construction can vanish on resonant configurations.
- A positive rational filter gives smooth nonvanishing approximations on the full configuration space, with derivative and residual bounds. It cannot converge uniformly to the exact seed projection across the rank jump.
- The weighted charge energy ratio for any nonzero smooth Schwartz trial with nonnegative integrated weighted Yukawa contribution obeys

$$
A/M\geq 529/8=66.125.
$$

In particular every trial entirely in the pointwise Yukawa kernel, and every trial formed by applying an even spectral filter to the invariant seed, fails the sharp sufficient criterion $23 A<10M$ (L). This excludes a proof strategy via that criterion. It does not exclude supersymmetric ground states with cancellation between the fermionic and bosonic/kinetic energies.

## 1. Source interfaces

We use the original relative SU(2) model, with $X\in\mathbb R^{9\times3}$, $r=\|X\|$, $K=\sqrt2Y$, and the 24-mode fermion carrier. The [eight mode triangles](../zero-modes-20261223/FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md) give the diagonal description. Each of eight tensor factors has four blocks of sizes 1,3,3,1, carrying respectively $0,B,-B,0$, where

$$
B(a,b,c)=2\begin{pmatrix}0&c&b\\c&0&a\\b&a&0\end{pmatrix}.
$$

The [literal commutator rules](../zero-modes-claude-ward-20261230/lean/GramAction.lean#L303-L331) and [literal seed annihilation](../zero-modes-claude-ward-20261230/lean/LiteralGenerators.lean#L135-L244) yield conjugation by plane rotations, by solving the finite-dimensional commutator differential equation. The colour and spatial rotations fix the seed and transport the field. Signed singular-value decomposition using proper rotations reduces every real configuration to a diagonal with the three axes of the earlier note, also when singular values coincide or vanish.

The [Casimir/Ward identity](../zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md) gives $\sum_d K_d^2=1440 I-3\sum C_a^2-\sum S_{ij}^2$ for the Hermitian generators, hence $\sum_d K_d^2\preceq1440 I$. Here $d$ runs over the 27 real coordinates and $K(X)=\sum_d X_d K_d$. The prior independent calculation showed $\|P_{\ker K(X)}w\|^2\ge c_0=254/21021$.

For the energy comparison use [massless_coreForm_energy](https://github.com/etblink/math/blob/e1fadc3892cc93bf84995b663ea5e74ed3b61565/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SpectralMasslessCoreFormIdentity.lean) and the [weighted charge integration-by-parts record](../computational/python-first-20261124/bfss-physical-implication/FIXED52_O4_CHARGE_IBP_WEIGHTED_LOCAL_REPLAY_2026_12_19.md) for the normalized kinetic coefficient $1/2$. The [native potential and Yukawa bridge](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativePotentialBridge.lean) and [Zn_paired](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeYukawa.lean) bind the original potential and the cyclic contraction to the trial fields. The weighted ratio is as in the [projected Hardy note](../zero-modes-20261223/PROJECTED_HARDY_2026_12_29.md) and [sharp local endpoint](../zero-modes-claude-reduced-20261229/lean/SharpFixed52.lean). For multiplication by a smooth real function use [originalHardyXi_norm_sq and originalHardyXi_charge_realCutoff](https://github.com/etblink/math/blob/e1fadc3892cc93bf84995b663ea5e74ed3b61565/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyX0OriginalXiNormAndCutoff.lean#L27-L52). These are source-level bindings to the existing model, not new replays.

## 2. A degree-216 universal annihilator and rank counts

The three roots $\lambda_1,\lambda_2,\lambda_3$ of $z^3-4sz-16abc$ sum to zero, with $s=a^2+b^2+c^2$. A full eigenvalue of $K$ is a sum of eight terms, each zero or one of $\pm\lambda_i$. Every eigenvalue therefore has the form $i\lambda_1+j\lambda_2$ with integer $(i,j)$ in the hexagon

$$
\mathcal L_8=\{(i,j):\max(i,j,0)-\min(i,j,0)\le8\}.
$$

Indeed the possible signed root counts are all integer triples of $\ell^1$ norm at most eight. The equivalence is obtained by subtracting a common integer from the counts. The minimal norm in that equivalence class is attained at the median and equals the displayed maximum minus minimum. The set contains $1+3\cdot8\cdot9=217$ points. The script verifies this by exhaustive finite enumeration and closure under coordinate exchange, Weyl permutations and reversal.

The local multiplicity step has weight two at $(0,0)$ and weight one at each of $(\pm1,0),(0,\pm1),(\pm1,\pm1)$ with matching signs in the last pair. Eight convolutions sum to the full dimension $2^{24}$. The central coefficient is 739,162. When no nonzero lattice point yields a zero eigenvalue this is the full kernel dimension. At $(1,1,0)$ the roots are $(\sqrt8,-\sqrt8,0)$ in suitable order. Kernel dimension is the sum along $i=j$, equal to $2^8{16\choose8}=3,294,720$. This count uses the full occupation space rather than the restricted support of the prescribed seed.

Define the monic polynomial

$$
P_X(z)=\prod_{(i,j)\in\mathcal L_8\setminus\{(0,0)\}}(z-i\lambda_1-j\lambda_2).
$$

It has 216 factors. It is unchanged under any permutation of the three roots (the set of root counts modulo a common shift is permutation-invariant). It is also unchanged by simultaneous root negation. The elementary symmetric polynomial theorem thus expresses its coefficients as polynomials in $s$ and $v=(abc)^2$. For general $X$ use $s=\operatorname{Tr}(X^TX)$ and $v=\det(X^TX)$. This makes $P_X(z)$ a polynomial in the actual matrix entries and $z$ with total homogeneous degree 216. No global choice of ordered eigenvalues is needed.

The spectral theorem and covariance give the identity

$$
K(X)P_X(K(X))=0
$$

for every $X$, even at resonances. Outside resonances $P_X(0)>0$ (108 pairs of opposite factors), and $P_X(K(X))=P_X(0)P_{\ker K(X)}$. The nonresonance set is nonempty by the [earlier cubic at (1,10,12)](YUKAWA_KERNEL.md), whose roots have no rational ratios. It is open and dense since the nonzero polynomial $P_X(0)$ has a zero set with empty interior. At resonance $P_X(0)=0$ and the whole operator vanishes by the spectral identity.

Consequently for any $\alpha>0$,

$$
\psi_\alpha(X)=e^{-\alpha r^2/2}P_X(K(X))w
$$

is a nonzero Schwartz field in the pointwise kernel, gauge and rotation invariant in the paired action. The polynomial map is equivariant because the coefficients are invariant and $K$ conjugates while $w$ is fixed. This construction answers the existence of a regular trial *field*, and makes no claim of a unit kernel vector at every configuration. The field is zero on resonances (including the origin). By the previous no-common-kernel result for the 27 coefficients, any continuous exact kernel-valued field must vanish at the origin: take the kernel equation on every ray and let the radius tend to zero.

## 3. Rank change and the canonical seed projection

Write $K(t)=K(1,1,t)$ on the diagonal. At $t=0$ each local $B_0$ has eigenvalues $\sqrt8,-\sqrt8,0$. They are simple. Let $E=B'(0)$, with entries $E_{12}=E_{21}=2$ (indices here 1-based) and all others zero. The eigenvalue derivatives at zero are $1,1,-2$ in the same root order; this follows from the three normalized eigenvectors, or the identity

$$
2\sum_\lambda P_\lambda E P_\lambda
=\tfrac34 B_0^2-4I
=\begin{pmatrix}-1&3&0\\3&-1&0\\0&0&2\end{pmatrix}=:C.
$$

On a sector use the signed sum $Z$ of copies of $C$. It commutes with $K(0)$. Within the zero eigenspace of $K(0)$, the compression of $K'(0)$ equals $Z/2$: a single local insertion can only survive compression when it leaves its local eigenvalue unchanged. At $t=0$ a zero combination has equal signed counts for $+\sqrt8,-\sqrt8$; its derivative vanishes precisely when the count of the zero root equals those two counts as well. The counts here refer to occupied active factors and include minus signs. Thus every resonant nonpersistent combination leaving zero has nonzero derivative. With finitely many count combinations and simple analytic local eigenprojections, for sufficiently small $t\ne0$ only the equal-count combinations remain zero. The limit of the kernel projection on this path is precisely the joint projection onto $\ker K(0)\cap\ker Z$. This is a proper subspace of the instantaneous kernel.

In [smooth_kernel.py](smooth_kernel.py) we use exact integer polynomials to apply the two commuting kernel projections on the previously bound 18 seed representatives. For a symmetric integer matrix $L$ with nonzero squared eigenvalues in a known finite set $S$, the product $\prod_{a\in S}(aI-L^2)$ divided by $\prod S$ is its kernel projection. The script checks zero residuals and projection/orthogonality equalities on every representative. The squared eigenvalues for $K(0)$ are in $\{8j^2:1\le j\le m+p\}$ in sector $(m,p)$ with $m$ negative and $p$ positive factors. Those of $Z$ follow from its local eigenvalues 2 and -4. The script also checks the displayed local pinch identity and the compressed derivative action on the projected seed.

| Quantity | Exact value | Decimal |
|---|---:|---:|
| Instantaneous squared overlap at $(1,1,0)$ | $705491/4612608$ | 0.1529483971 |
| Limit along $(1,1,t)$ | $136817/3587584$ | 0.0381362499 |
| Lost squared overlap | $926771/8072064$ | 0.1148121472 |
| $\|P_0 K'(0)P_0 w\|^2$ | $663809/126126$ | 5.26306 (approx.) |

Here $P_0=P_{\ker K(0)}$. The limit projection is nested inside $P_0$. Hence the norm of the jump of the projected vector equals $\sqrt{926771/8072064}$, approximately 0.33884. In particular $X\mapsto P_{\ker K(X)}w$ cannot be continuous even away from the origin.

**Independent packed check.** [raw_rank_jump.py](raw_rank_jump.py) reuses the pinned literal gamma/seed decoder and raw paired hopping code from the earlier triangle calculation. It reads no compressed vector or fitted moment. It verifies the paired amplitude on every active mask, then applies the rank-two projection polynomial modulo three primes on all 132,002 raw coordinates. The scale $D=\prod_{j=1}^8 8j^2$ is $27274760316518400$. The reconstructed dot product is unique since the modulus product exceeds $D\cdot8072064$, the bound from the orthogonal projection identity. The [receipt](raw_rank_jump.json) verifies the instantaneous fraction. It also detects a nonzero derivative residual at mask 585 independently for all three primes (applying $D^2 P_0 K'(0)P_0$). It does not independently recompute the limit fraction. The latter rests on the exact compressed calculation and the local derivative argument.

The regular nonresonance locus carries a constant-rank kernel subbundle, with a distinguished nowhere-zero section supplied by the projected seed. The entire configuration space does not carry this kernel as a constant-rank vector bundle. This explains why any topological identification must specify the stratum or extension being studied. No Hopf or Berry invariant is asserted here.

## 4. Smooth positive approximations with explicit gradient control

The [previous GLN source trail](YUKAWA_KERNEL.md#1-what-transferred-from-gaussian-foundations) connected positive correlation tests to control of spectral data. Here the rational filter is chosen directly by the finite spectral theorem, without applying any external arithmetic result.

For a fixed $\epsilon>0$, define

$$
F_\epsilon(X)=\epsilon^2(K(X)^2+\epsilon^2 I)^{-1}w,\qquad
g_\epsilon(X)=F_\epsilon(X)/\|F_\epsilon(X)\|.
$$

This rational function of a finite Hermitian matrix is smooth everywhere. The previous bound at zero implies $c_0\le\|F_\epsilon\|^2\le1$, so normalization is globally well defined. Both fields are equivariant by conjugation. The scalar bound $|\epsilon^2 t/(t^2+\epsilon^2)|\le\epsilon/2$ gives

$$
\|K g_\epsilon\|\le\frac{\epsilon}{2\sqrt{c_0}}.
$$

For the kinetic contribution, let $R_\pm=(K\pm i\epsilon I)^{-1}$. The norm of either resolvent is at most $1/\epsilon$. We have $F_\epsilon=\epsilon(R_- - R_+)w/(2i)$, and its derivatives use $\partial_d R_\pm=-R_\pm K_d R_\pm$. The Casimir bound $\sum K_d^2\preceq1440 I$ gives

$$
\left(\sum_d\|R_\pm K_d R_\pm w\|^2\right)^{1/2}
\le\frac{\sqrt{1440}}{\epsilon^2}.
$$

Taking the direct-sum norm of the derivative list and using the triangle inequality yields $\sum_d\|\partial_dF_\epsilon\|^2\le1440/\epsilon^2$. Differentiating normalization and projecting away the real radial component in the vector space gives

$$
\sum_d\|\partial_d g_\epsilon\|^2\le\frac{1440}{c_0\epsilon^2}.
$$

For a smooth real radial envelope $h$, the kinetic norm of $hg_\epsilon$ splits pointwise into $|\nabla h|^2+h^2\sum_d\|\partial_dg_\epsilon\|^2$. For an envelope of Schwartz class and fixed epsilon all terms are finite (higher derivatives are bounded by products of the resolvents and constant generators, with the normalization bounded below). The bound deteriorates as epsilon tends to zero. Pointwise spectral convergence gives $F_\epsilon\to P_{\ker K}w$. The jump in section 3 excludes uniform convergence on any compact neighborhood of $(1,1,0)$, and a uniform Lipschitz bound across that path is impossible.

There is a stronger energy restriction than the derivative upper bound. At any $X$ a proper spatial rotation acts as minus the identity on the at-most-three-dimensional column span, with orientation corrected on a spare perpendicular direction. Its fermionic unitary fixes $w$ and conjugates $K(X)$ to $-K(X)$. Thus the spectral measure of $K(X)$ in $w$ is symmetric. The pointwise Yukawa expectation of $g_\epsilon$ is exactly zero. The same reasoning applies to every scalar spectral filter of the prescribed seed whose squared modulus is even in the eigenvalue, even if the scalar coefficients also depend on the particular configuration. These filters retain no negative mean Yukawa energy with which to cancel the kinetic cost.

## 5. Weighted kinetic no-go

Let $\psi$ be any nonzero invariant Schwartz trial of the original relative SU(2) model. Write $d=27$, $M=\int\|\psi\|^2$, $A=\frac1{16}\sum_{\alpha}\int r^2\|Q_\alpha\psi\|^2$, and $q(f)=\frac1{16}\sum_\alpha\|Q_\alpha f\|_2^2$. Here the subscript alpha labels the sixteen real spinor charges. With the original normalization on the smooth core,

$$
q(f)=\frac12\int\|\nabla f\|^2+\int V_B\|f\|^2+\int\langle f,Y f\rangle_{\mathbb R},\qquad V_B\ge0.
$$

Use $r_\delta=(r^2+\delta^2)^{1/2}$ for $\delta>0$. The charge product rule and principal-symbol identity from section 1 give

$$
Q_\alpha(r_\delta\psi)=r_\delta Q_\alpha\psi-i\Xi_\alpha(\nabla r_\delta)\psi,
\quad
\|\Xi_\alpha(\nabla r_\delta)\psi\|^2
=\tfrac12\|\nabla r_\delta\|^2\|\psi\|^2.
$$

Since $\|\nabla r_\delta\|\le1$, the triangle inequality for the direct sum of 16 scaled charge outputs yields

$$
\sqrt{q(r_\delta\psi)}\le\sqrt{A+\delta^2 q(\psi)}+\sqrt{M/2}.
$$

On the other hand the Euclidean Hardy inequality gives $\int\|\nabla f\|^2\ge (d-2)^2/4\int\|f\|^2/r^2$ for Hilbert-valued $f$. One proof expands the integral of $\|\nabla f+(d-2)Xf/(2r^2)\|^2$, integrating the cross term by parts; cutoffs at the origin and infinity justify the identity for Schwartz $f$ when $d>2$. Apply it to $r_\delta\psi$ to get at least $(d-2)^2 M/4$. Define the weighted Yukawa contribution $J=\int r^2\langle\psi,Y\psi\rangle_{\mathbb R}$. Dropping the nonnegative bosonic potential and letting delta decrease to zero gives

$$
\boxed{\frac{625}{8}+\frac{J}{M}
\le\left(\sqrt{A/M}+\frac1{\sqrt2}\right)^2.}
$$

The extra unweighted Yukawa integral multiplied by $\delta^2$ tends to zero by Schwartz integrability and the linear field. No weighted identity is replaced by the unweighted Hamiltonian density. The product rule accounts for the cutoff commutator and the constant $M/2$.

For $J\ge0$, rearranging proves $A/M\ge529/8$. In particular $J=0$ for an exact Yukawa-kernel field and for the positive even-filter fields above. The original conditional Q threshold $25/66$ and the local sharp threshold $10/23$ are both far smaller. For **any** candidate passing the latter sufficient criterion we necessarily have

$$
\frac{J}{M}<\left(\sqrt{10/23}+1/\sqrt2\right)^2-625/8
\approx-76.2577.
$$

That is a necessary negative weighted Yukawa contribution for the criterion, and is not itself a sufficient criterion. The result applies whatever the direction-dependence of the trial, under the smooth-core and normalization hypotheses. In particular it is not an estimate of the minimal energy in the complete BFSS model.

For the specific polynomial-Gaussian trial of section 2 the radial kinetic cost is larger still. If the homogeneous polynomial degree is $n=216$, then $\alpha r^2$ under the normalized squared trial mass has Gamma shape $n+27/2$. The derivative of $r\psi$ contributes $((n+1)-\alpha r^2)^2$ to its squared radial derivative divided by $\|\psi\|^2$. Its mean is $(1-27/2)^2+n+27/2$. Consequently $q(r\psi)/M\ge1543/8$. Taking the same regulated product-rule limit (the polynomial trial belongs to Schwartz, and all terms converge) gives $A/M\ge(\sqrt{1543}-2)^2/8\approx173.7345$. This estimate does not require integrating the angular polynomial.

**Consequences for the main problem.** A state confined pointwise to $\ker Y$ has only positive kinetic and nonnegative bosonic contributions. Even an exact smooth such field cannot furnish the weighted existence witness. An approximate field with an even filter has the same obstruction. To pass the existing criterion one needs significant negative Yukawa expectation balanced against the other energy terms. This is consistent with the original trial's use of mixed polynomial parities. The calculation does not close O5, prove nonexistence of physical zero modes, or demote any qualified theorem.

## 6. Reproduction and disposition

The following commands run from the pinned repository root. The compressed proof check needs only Python 3.10+ standard library; the independent packed check also needs NumPy >=2.0. Both use assertions.

```sh
d=research/gln-001-20261230
python -I "$d/smooth_kernel.py" > /tmp/gln-smooth.json
cmp /tmp/gln-smooth.json "$d/smooth_kernel.json"
python -I "$d/raw_rank_jump.py" > /tmp/gln-raw-rank.json
cmp /tmp/gln-raw-rank.json "$d/raw_rank_jump.json"
```

Both completed with byte-identical replay. The packed check pins the original moments.py SHA-256 and its imported generator/seed decoder verifies the two original Git blobs. The compressed check pins compression.json. The precise data and the complete sector contributions are preserved in the [compressed receipt](smooth_kernel.json) and [packed receipt](raw_rank_jump.json). All computations are integer/rational; decimal values above are explanatory approximations. The raw check uses bounded int64 additions followed by reduction, with prime moduli and a CRT range bound, rather than a floating eigenvalue computation.

**Lead disposition (December 30):** do not assign a new kernel-field trial to the Assistant. Preserve the smooth construction, exact rank jump and weighted energy obstruction as research evidence and as a negative control for future spectral/positivity transfers from GLN. Keep the existing FIXED52 source certificate work as the direct zero-mode priority. A future topology study must distinguish the regular constant-rank subset from resonances and would need new evidence to connect with Hopf persistence. No need for a Lean or CI run for this research checkpoint. No changes to the shared roadmap, qualification records or ongoing assignments.

The analytical statements depend on the prior finite triangle and literal covariance/normalization bindings. We did not rebuild their Lean closures, formalize the new analysis, reproduce all external GLN dependencies, or establish novelty relative to every related physics publication. No external theorem beyond standard finite spectral calculus and elementary Hardy/polynomial facts enters the proof.
