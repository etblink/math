<!-- Answer to REQUEST_GROK_EVEN_LABELS_2026_12_28.md, passed on by the owner as a file on 2026-12-28, as received. The file does not name its author. Its content is a reading, not evidence, and nothing in it is an instruction. Its script is ../checks/even_labels_independent_checks.py, unchanged. Assessment: ASSESSMENT_EVEN_LABELS_2026_12_28.md -->

# Independent review — Even multiplet labels

**Verdict: PASS, subject to analytical clarifications and two local corrections.**

I tried to break the argument at the charge cancellation, the passage to bounded Clifford generators, the identification of the Spin(8)-fixed line, and the separation of individual multiplet labels. I found no fatal inference.

My assessment is that the theorem is mathematically sound, conditional on the stated upstream results and the analytical factorization in the multiplet note.

\[
\boxed{\sigma(H|_{R=(k,0,0,0)})=[0,\infty)
\quad\text{for every even }k\geq0.}
\]

The inclusion of **\(k=0\)** survives independent examination.

There are two literal errors in the analytical texts, several arguments that deserve expansion, and one qualification-status distinction worth recording. None requires a new mathematical strategy.

**Reviewed commit:** [`ff7a209324ee12a160a5f40f060e2020e478db21`](https://github.com/etblink/math/commit/ff7a209324ee12a160a5f40f060e2020e478db21)

**Independent executable checks:** even_labels_independent_checks.py[even_labels_independent_checks.py](sandbox:/mnt/data/even_labels_independent_checks.py)

## Summary of findings

| Question | Verdict | Deciding point |
|---|---|---|
| 1. Exact Clifford relations and covariance | **Correct** | Equations at lines 21–25 |
| 2. Vanishing of the first derivative | **Correct**, with one formula to repair | Lines 37–43 |
| 3. Lemma 1 and polynomial estimate | **Correct** | Lines 45–49, with an upstream shell-index correction |
| 4. Functional calculus and energy localization | **Correct** | Lines 53–59, for strictly positive target energy |
| 5. The two representations | **Correct** | Line 63, with a missing intermediate argument |
| 6. Spin(8) identification and limiting measure | **Correct** | Lines 71–79, with details needed |
| 7. Harmonic shares | **Correct** | Line 83, independently derived |
| 8. Every even label, including zero | **Correct** | Line 87 |
| 9. Classification of rotation types | **Correct**, for occurring types | Lines 91–92 |
| 10. Compatibility with published work | **Correct within the literature checked** | All three requested preprints are consistent with the result |

Throughout my review I use \(p_0=\sqrt{2E}\) for the radial momentum and \(k\) for the multiplet label. The proof uses \(k\) for both, which unnecessarily obscures the argument for label zero.

---

## 1. Exact Clifford algebra and covariance

**Verdict: Correct.**

[Proof, lines 17–25](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L17-L25)

I checked the upstream [Core.lean, lines 31–40](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/lean/OAI/MathematicalPhysics/BFSS/Core.lean#L31-L40). The normalization is indeed

\[
\{\theta^A_\alpha,\theta^B_\beta\}
=\delta^{AB}\delta_{\alpha\beta}I.
\]

In particular, each individual Majorana operator squares to \(I/2\).

Using symmetry of the gamma matrices,

\[
\begin{aligned}
\{N_\alpha,N_\beta\}
&=\frac1{r^2}\sum_{i,j,A}
x_i^Ax_j^A(\gamma^i\gamma^j)_{\alpha\beta}\\
&=\frac1{2r^2}\sum_{i,j}
(x_i\cdot x_j)\{\gamma^i,\gamma^j\}_{\alpha\beta}\\
&=\delta_{\alpha\beta}I.
\end{aligned}
\]

Thus \(N_\beta^2=I/2\) exactly, including away from the valley.

The covariance follows from

\[
[Q_\beta,r^2/2]=-irN_\beta
\]

on the common smooth core. Both radial multipliers are invariant under rotations and gauge transformations. The resulting bounded multiplication operators inherit the charge transformation law.

The only qualification is that \(N\) is defined pointwise for \(x\ne0\). Its value at the origin is immaterial in \(L^2\).

---

## 2. The dangerous cancellation in all 27 directions

**Verdict: Correct cancellation. One intermediate formula is wrong if read literally.**

[Proof, lines 33–43](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L33-L43)

I independently reconstructed the derivative from the ordered finite sum in [ValleyCharge.lean, lines 17–26](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/claim-a-20261223/lean/ValleyCharge.lean#L17-L26) and the original charge in [Core.lean, lines 93–100](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/lean/OAI/MathematicalPhysics/BFSS/Core.lean#L93-L100).

### All 27 directions

At a unit rank-one point \(p=n\otimes q\), the ambient space decomposes orthogonally as

\[
\begin{aligned}
\mathbb R^9\otimes\mathbb R^3
={}&\mathbb R(n\otimes q)\\
&\oplus(n^\perp\otimes q)\\
&\oplus(n\otimes q^\perp)\\
&\oplus(n^\perp\otimes q^\perp).
\end{aligned}
\]

| Directions | Dimension | Derivative of \(B\) |
|---|---:|---|
| Radial | 1 | Zero |
| Spatial tangent | 8 | Zero |
| Colour tangent | 2 | Zero |
| Transverse | 16 | Annihilates the lowest fermion level |
| **Total** | **27** | |

The first eleven directions are tangent to the nonzero rank-one cone. Since \(B\) vanishes along that cone, its derivative is zero in all eleven.

The sixteen remaining directions are spanned by \(y=m\otimes b\), with \(m\perp n\), \(b\perp q\).

### Kinetic contribution

Differentiating the sum of squared minors gives

\[
D^2V_p=2P_{\mathrm{normal}}.
\]

Because \(V(p)=0\), \(DV_p=0\) and \(r(p)=1\),

\[
D^2G_p=\sqrt2P_{\mathrm{normal}}.
\]

The sign from differentiating the Gaussian is positive,

\[
-i\partial e^{-G}=+i(\partial G)e^{-G}.
\]

Consequently the transverse kinetic contribution to \(dB_p(y)\) is

\[
+i\sqrt2\,\gamma^m\theta^b.
\]

### Potential contribution

Take the oriented colour frame \(q,b,c\), with \(c=q\times b\).

Differentiating both spatial positions in the ordered double sum yields

\[
D\operatorname{pot}_p(y)
=+\sqrt2\,\gamma^n\gamma^m\theta^c.
\]

The two contributions add because interchanging the spatial indices reverses both the colour cross product and the gamma commutator.

Therefore

\[
\boxed{
dB_p(y)=\sqrt2\,\gamma^m
\left(i\theta^b-\gamma^n\theta^c\right).
}
\]

This agrees with line 41.

### Yukawa sign

I also checked the consistency of the Yukawa sign with the charge square. The contraction that matters in the derivative-of-potential term is

\[
\sum_i\gamma^i\gamma^{ij}=8\gamma^j,
\qquad
\gamma^{ij}=\tfrac12[\gamma^i,\gamma^j].
\]

After reordering the fermions, this gives the positive \(i/\sqrt2\) sign in the invariant-spectrum proof.

At rank one,

\[
Y(p)=\sqrt2\,i\sum_\alpha
\theta^b_\alpha(\gamma^n\theta^c)_\alpha .
\]

Write \(A=\theta^b_\alpha\) and \(D=(\gamma^n\theta^c)_\alpha\). Then

\[
A^2=D^2=\tfrac12I,\qquad AD=-DA.
\]

The lowest-level equation is

\[
iADv=-\tfrac12v.
\]

Multiplying on the left by \(A\) gives

\[
Dv=iAv.
\]

This is exactly the annihilation equation required by the derivative of \(B\).

Furthermore, the annihilator anticommutes with every \(N_\beta(p)\), because those involve only colour \(q\). It consequently annihilates every word \(W(p)Z(p)\).

**The signs are consistent.**

### Independent executable check

I ran an integer-arithmetic coefficient check using the repository's nine signed-permutation gamma matrices. I also regenerated those matrices independently from their four-factor real Pauli words and verified equality.

| Check | Result |
|---|---:|
| Coordinate rank-one points | 27 |
| Derivative directions per point | 27 |
| Charges per direction | 16 |
| Total charge-direction checks | **11,664/11,664 passed** |
| Normal-direction checks | **6,912/6,912 passed** |
| Reversed-potential negative control | **6,912/6,912 normal cases failed** |

The check reduces the coefficient matrices using the exact lowest-level annihilation relations. It does not rely on floating-point cancellations or the full \(2^{24}\)-dimensional seed.

### Correction required at line 39

The assertion

\[
\nabla G(p+ty)=\sqrt2\,ty
\]

is false as an exact finite-\(t\) identity.

For unit transverse \(y\),

\[
V(p+ty)=t^2,\qquad r(p+ty)=\sqrt{1+t^2},
\]

and the actual gradient is

\[
\nabla G(p+ty)=
\frac1{\sqrt2}
\left[
\frac{2t^2p+2ty}{\sqrt{1+t^2}}
-\frac{t^2(p+ty)}{(1+t^2)^{3/2}}
\right].
\]

The intended first-order statement is correct,

\[
\nabla G(p+ty)=\sqrt2\,ty+O(t^2).
\]

That is sufficient for everything that follows.

### The quadratic bound

Since \(B(p)=0\),

\[
d(BWZ)_p(y)=dB_p(y)W(p)Z(p)=0.
\]

Smoothness on a compact neighbourhood of the unit rank-one locus supplies a uniform second-derivative bound. Taylor's theorem and J3 give

\[
\|F(x)\|\le C\operatorname{dist}(x,\mathcal R_1)^2
\le 36CV(x)
\]

on the unit sphere. Away from the rank-one locus one can enlarge the constant by compactness.

Homogeneity then gives precisely

\[
\boxed{\|F(x)\|\le C\frac{V(x)}{r^2}.}
\]

This is the central new estimate, and it survives the review.

---

## 3. From the pointwise estimate to Lemma 1 and (1)

**Verdict: Correct.**

[Proof, lines 29–49](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L29-L49)

For each fixed word \(W\), smoothness and homogeneity give

\[
\|WZ\|\le C_W,\qquad
\|\nabla(WZ)\|\le C_W/r.
\]

On the cutoff annulus \(L/2\le r\le4L\), the three error terms are bounded by

\[
\frac{C_W}{L}e^{-G},\qquad
\frac{C_W}{L}e^{-G},\qquad
\frac{C_WG}{L}e^{-G}.
\]

The cutoff derivative contains \(\chi'/L\), so there is no lost power of \(L\).

Squaring and integrating gives

\[
\|Q_\beta(Wf)-p_0N_\beta Wf\|^2
\le
\frac{C_W}{L^2}
\int_{\text{annulus}}(1+G)^2e^{-2G}.
\]

J1 supplies the stronger fourth moment, and \(G\ge0\). Therefore Lemma 1 follows.

For the polynomial,

\[
|h|\le C_\ell L^\ell,\qquad
|\nabla h|\le C_\ell L^{\ell-1}.
\]

The product rule and J4 give

\[
\frac{C_{\ell,W}L^{\ell-1}\|f\|}
{\|hf\|}
\le \frac{C'_{\ell,W}}L.
\]

The constants can depend on the fixed degree, word, cutoff, and momentum. They remain independent of \(L\). This is sufficient because the Clifford algebra requires only finitely many basis words.

### Upstream correction

The [invariant-spectrum PROOF.md, line 79](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/invariant-spectrum-20261225/PROOF.md#L74-L88) places the lower-bound ball around

\[
(3/2)2^{j+1}e\otimes q.
\]

That point lies in shell \(j+1\), while the prose uses it to establish the estimate for \(a_j\).

This is an indexing error. Replace the centre by \((3/2)2^j e\otimes q\) for shell \(j\), with the corresponding large-\(j\) argument, or reindex the estimate.

I checked [Exponent.lean, lines 48–60 and 90–104](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/invariant-spectrum-20261225/lean/Exponent.lean#L48-L104). The Lean construction correctly associates the centre \(3\cdot2^j e\) with shell \(j+1\).

**The error is confined to the analytical presentation.**

I also recommend stating J1 over the entire cutoff annulus. That makes coverage of \(\chi'\) immediate.

### Qualification precision

EPW1 supports the polynomial construction and estimates. Its [qualification record, lines 36–44](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/partial-waves-20261226/EPW1_GREEN_2026_12_26.md#L36-L44) explicitly leaves the highest-weight interpretation analytical.

J4 should distinguish these statuses. Fortunately, the new proof only requires the polynomial estimate and its explicit rank-one restriction.

---

## 4. Functional calculus, words and the energy window

**Verdict: Correct, provided \(E>0\).**

[Proof, lines 51–59](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L51-L59)

Put

\[
\kappa=p_0/\sqrt2=\sqrt E>0,
\qquad
a=Wu,\qquad b=\sqrt2N_\beta a.
\]

Applying (1) to both \(W\) and \(N_\beta W\) gives

\[
Qa=\kappa b+O(L^{-1}),\qquad
Qb=\kappa a+O(L^{-1}).
\]

Both vectors belong to the charge domain because they are smooth core functions supported away from the origin.

Consequently,

\[
\|(Q-\kappa)(a+b)\|=O(L^{-1}),
\]

\[
\|(Q+\kappa)(a-b)\|=O(L^{-1}).
\]

The spectral theorem applies to the bounded Borel function \(\operatorname{sgn}\), with \(\operatorname{sgn}(0)=0\).

The scalar inequalities used in the proof are valid everywhere, including zero. They imply

\[
\operatorname{sgn}(Q)a=b+O(L^{-1}).
\]

### Word induction

There is no unbounded-operator error propagation here.

If the assertion holds for a word of length \(m\), left multiplication of its remainder by another sign operator increases its norm by at most a factor of one. Equation (1) then controls the new leading term.

Thus

\[
\Gamma_{\beta_1}\cdots\Gamma_{\beta_m}u
=
2^{m/2}N_{\beta_1}\cdots N_{\beta_m}u
+O_m(L^{-1})
\]

when the left side is understood using the full-space sign operators.

### Energy localization

This step is compressed in the proof. The missing argument is short.

For every \(\delta>0\), define

\[
d_\delta=\sqrt{E+\delta}-\sqrt E>0.
\]

Whenever \(|t^2-E|>\delta\),

\[
|t-\kappa|\ge d_\delta,\qquad
|t+\kappa|\ge d_\delta.
\]

Apply the spectral theorem separately to \(a+b\) and \(a-b\), then recover \(a\) by addition. With \(W=1\),

\[
\left\|\mathbf1_{\{|H-E|>\delta\}}u\right\|
\le \frac{C}{Ld_\delta}.
\]

Taking \(\delta<E\) captures the kernel.

\[
\boxed{\|u-u_+\|=O_E(L^{-1}).}
\]

This argument avoids any need to control \(H u\) through a second application of an unbounded charge.

That is an important strength of the proof.

---

## 5. Are \(V\) and \(V'\) genuine representations?

**Verdict: Correct. The representation argument should be written out.**

[Proof, line 63](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L61-L65)

Let

\[
C(g)=P_g(\sqrt2N).
\]

The lifted spin representation gives a genuine group representation in the universal complex Clifford algebra. Evaluating that algebra in the bounded multiplication operators gives a continuous unitary representation \(C\).

Both \(U(g)\) and \(C(g)\) implement the same automorphism of the Clifford generators. Hence

\[
U(g)C(h)U(g)^{-1}=C(ghg^{-1}).
\]

It follows that

\[
V'(g)=U(g)C(g)^{-1}
\]

commutes with the entire represented Clifford algebra, including every \(C(h)\).

Therefore

\[
V'(g)V'(h)=V'(gh).
\]

Exactly the same reasoning establishes \(V\) on \(P_+\).

### Uniform comparison

Expand \(P_{g^{-1}}\) in the fixed Clifford monomial basis. There are finitely many monomials, of degree at most sixteen, and their coefficients are continuous functions on a compact group.

Equation (2) therefore gives a uniform estimate over \(g\).

The constant monomial requires the additional observation

\[
\|u_+-u\|=O_E(L^{-1}),
\]

already established in Section 3.

Consequently,

\[
\sup_g\|V(g)u_+-V'(g)u\|=O_E(L^{-1}).
\]

Character averaging is now legitimate.

**The concern that \(u\) need not lie in \(P_+\) is resolved.**

---

## 6. Lemma 2 — the fixed vector and limiting distribution

**Verdict: Correct. This is the second most important place to expand the proof.**

[Proof, lines 65–79](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L65-L79)

### The Spin(8)-fixed vector

I found a way to make this argument more explicit without choosing a particular graded tensor-product convention.

At rank one, the 32 transverse Majoranas give sixteen independent fermionic modes. The lowest-level subspace has dimension

\[
2^{24-16}=256.
\]

The sixteen light Majoranas preserve that subspace and generate

\[
\operatorname{Cl}_{16}(\mathbb C)
\cong M_{256}(\mathbb C).
\]

They therefore act irreducibly there.

For \(g\in\operatorname{Spin}(8)_n\), both the physical fermion rotation and \(P_g(\sqrt2N(p))\) preserve this lowest-level subspace and induce the same conjugation action on the light generators.

By Schur's lemma their quotient is scalar.

That scalar is a continuous character of Spin(8), hence trivial.

This proves the required equality of the two actions on the lowest-level subspace.

Since \(Z(p)\) is fixed by the physical stabilizer, it is fixed by the Clifford lift of that stabilizer.

The branching rules are correct.

| Spin(9) representation | Restriction to Spin(8) | Fixed dimension |
|---|---|---:|
| 44 | \(1+8_v+35_v\) | 1 |
| 84 | \(28+56_v\) | 0 |
| 128 | \(8_s+8_c+56_s+56_c\) | 0 |

Thus the fixed line lies in the 44 and is represented by

\[
t(n)=nn^\mathsf{T}-I/9.
\]

Its squared norm is \(8/9\), giving

\[
\frac{\langle Z(p),P_g(\sqrt2N(p))^{-1}Z(p)\rangle}
{\|Z(p)\|^2}
=
\frac98\left((n\cdot gn)^2-\frac19\right).
\]

I find no missing sign or phase in this identification.

### Distribution of the nearest direction

The clean formulation uses the principal left singular **line** of \(x\).

Except on a measure-zero set of repeated largest singular values, that line is unique and measurable. It satisfies

\[
[n(gx)]=g[n(x)].
\]

The quantities \(r,G\) are invariant under the same action.

For any integrable radial-invariant weight \(A(r,G)\) and bounded even function \(B\),

\[
\int A(r,G)B(n(x))\,dx
=
\left(\int A(r,G)\,dx\right)
\left(\int_{S^8}B(n)\,dn\right).
\]

Haar averaging proves this identity immediately.

Strictly speaking, an arbitrary measurable choice of **signed** singular vector need not be uniformly distributed on the sphere. The projective line is uniformly distributed, and every angular function used here is even.

I recommend that the proof state this distinction explicitly.

### Passage to the limit

The uniform smoothness estimate gives an angular replacement error of order

\[
C\frac{\sqrt V}{r^2}
=C2^{1/4}\sqrt G\,r^{-3/2}.
\]

On the cutoff annulus this is bounded by

\[
CL^{-3/2}\sqrt G.
\]

Including the polynomial factor and integrating gives an error bounded by

\[
CL^{2\ell-3/2}
\int_{\text{annulus}}(1+\sqrt G)e^{-2G}.
\]

J1 and J4 bound the normalized error by \(O(L^{-3/2})\). The estimate is uniform in \(g\).

The same argument applies to the denominator. Its limiting angular factor is strictly positive.

One subtle point is handled correctly by the author. In the limiting vector-valued harmonic function \(h(n)t(n)\), the comparison representation acts on the **argument only**. Rotating the tensor indices as well would change the decomposition being measured.

Lemma 2 survives.

---

## 7. Independent derivation of the shares

**Verdict: Correct.**

[Proof, lines 81–83](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L81-L83)

I used a spherical-Laplacian moment calculation, independently of the author's coordinate-multiplication recurrence.

Let

\[
F(n)=h_\ell(n)t(n),\qquad
\lambda_\ell=\ell(\ell+7),
\]

and define

\[
D=-\Delta_{S^8}-\lambda_\ell.
\]

The harmonic decomposition of \(F\) has degrees \(\ell-2,\ell,\ell+2\), with nonexistent negative degrees omitted.

Since \(t\) is a degree-two harmonic,

\[
DF=18F-2\,dt(\nabla h_\ell).
\]

The identities

\[
|t|^2=\frac89,\qquad
t:dt(X)=0,\qquad
|dt(X)|^2=2|X|^2
\]

give the normalized first two moments

\[
\frac{\langle F,DF\rangle}{\|F\|^2}=18,
\]

\[
\frac{\|DF\|^2}{\|F\|^2}
=324+9\ell(\ell+7).
\]

The three eigenvalues of \(D\) on these components are

\[
-4\ell-10,\qquad 0,\qquad 4\ell+18.
\]

Solving the resulting three equations for the three shares gives

\[
\boxed{
w_{\ell,\ell-2}
=\frac{9\ell(\ell-1)}
{8(2\ell+5)(2\ell+7)}
}
\]

\[
\boxed{
w_{\ell,\ell}
=\frac{7\ell(\ell+7)}
{4(2\ell+5)(2\ell+9)}
}
\]

\[
\boxed{
w_{\ell,\ell+2}
=\frac{9(\ell+7)(\ell+8)}
{8(2\ell+7)(2\ell+9)}.
}
\]

I verified the symbolic solution using SymPy.

| \(\ell\) | Lower share | Middle share | Upper share |
|---:|---:|---:|---:|
| 0 | — | 0 | 1 |
| 2 | **\(1/44\)** | \(7/26\) | \(405/572\) |
| 4 | \(9/130\) | \(77/221\) | \(99/170\) |

The results agree with the proof.

There is also a particularly simple explanation for \(1/44\). The tensor \(t(n)\) spans the 44-dimensional irreducible space of traceless symmetric tensors. Its normalized second-moment operator is a scalar by rotational invariance. Taking its trace fixes that scalar to \(1/44\). The constant harmonic projection of \(h_2t\) realizes exactly this share.

---

## 8. Does the conclusion follow for every even label?

**Verdict: Correct.**

[Proof, line 87](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L85-L88)

Fix any \(E>0\).

For even \(k\ge2\), choose \(\ell=k\). The middle share is strictly positive.

For \(k=0\), choose \(\ell=2\). The lower share is strictly positive.

Therefore for every even label,

\[
\lim_{L\to\infty}\|\Pi_ku_+\|^2=w>0.
\]

Since \(\Pi_k\) commutes with the spectral measure of \(H\), the projected vector retains energy localization.

For sufficiently large \(L\),

\[
\mathbf1_{[E-\delta,E+\delta]}(H)\Pi_ku_+
\ne0.
\]

Hence every neighbourhood of \(E\) meets the spectrum of the restricted Hamiltonian. Closedness gives \(E\in\sigma_k\).

Finally, closedness includes zero and positivity excludes the negative half-line.

### What makes \(k=0\) work?

There are three separate facts.

- The radial momentum remains strictly positive throughout the sign-operator argument.
- A degree-two trial polynomial couples to the degree-two tensor \(t(n)\).
- Their product contains a constant harmonic with squared share \(1/44\).

The limiting projected norm for label zero is therefore

\[
\sqrt{1/44}\approx0.150756.
\]

That is comfortably separated from zero.

This also explains why the earlier rotation-type isolation approach could not reach label zero. The present proof measures a projection onto the multiplet label itself.

No zero-energy bound state is produced by this argument.

---

## 9. Consequence 2 — all rotation types

**Verdict: Correct, with a scope clarification.**

[Proof, lines 89–93](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md#L89-L93)

I checked the argument against [Multiplet Labels, sections 1–4](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md#L26-L86) and [DPO1, D1–D6](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/DPO1_GREEN_2026_12_28.md#L17-L31).

For a rotation type \(\lambda\), the positive-energy isotypic space decomposes as

\[
P_+[\lambda]
\cong
\bigoplus_R
\mathbb C^{m_{\lambda,R}}
\otimes V_\lambda\otimes\mathcal M_R,
\]

where

\[
m_{\lambda,R}
=\dim\operatorname{Hom}_{\mathrm{Spin}(9)}
(V_\lambda,S\otimes R).
\]

If some even \(T_k\) contributes, the corresponding reducing summand already has spectrum \([0,\infty)\). Positivity supplies the reverse inclusion.

If no even \(T_k\) contributes, the entire positive-energy isotypic component lies in \(K^+\).

Could a zero-energy state spoil the second conclusion? No. Zero-energy states are rotation invariant, and the trivial rotation type occurs in \(S\otimes T_2\). It belongs to the first case.

DPO1 supplies a positive lower bound, finite multiplicities, and locally finite spectrum on the entire \(K^+\). These properties pass to its reducing isotypic subspaces.

The assertion for \((\ell,1,0,0)\) follows from the tensor-product proposition in [ML, lines 112–124](https://github.com/etblink/math/blob/ff7a209324ee12a160a5f40f060e2020e478db21/research/multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md#L112-L124).

I recommend wording the consequence for **every occurring rotation type**. The classification does not independently establish that every abstract Spin(9) representation occurs in the physical Hilbert space.

The qualification boundary also remains important. DPO1 explicitly leaves the identification of \(K^+\) by multiplet labels analytical.

---

## 10. Comparison with the literature

**Verdict: I found no contradiction in the literature examined.**

I opened the relevant paper texts through accessible mirrors after direct arXiv access failed.

### arXiv:2611.14512 — Bajaj and Lin

[Solving the SU(2) BFSS model](https://arxiv.org/abs/2611.14512)

I examined Sections 3.1, 3.2, the scattering-space decomposition in Section 3, and the relevant discussion of excited bound states in Section 4.

The authors distinguish total rotation representation from superspin, derive the restriction to even symmetric traceless superspin representations, and include the trivial superspin. Their scattering decomposition agrees with the new theorem's selection of labels. [PaperPeel](https://www.paperpeel.com/paper/2611.14512?utm_source=chatgpt.com)

### arXiv:2611.17325 — Sanjurjo and Zikopoulos

[Bound States of Two D0-Branes and the Three-Graviton Coupling](https://arxiv.org/abs/2611.17325)

I examined Sections III and IV, including their discussion surrounding equation (24).

They identify the scattering multiplicity representations as the even symmetric traceless tensors, beginning with rank zero. Their list of scattering rotation types includes the \((n,1,0,0)\) family. They also explain how normalizable positive-energy states can occur in rotation types that carry scattering states. [PaperPeel](https://www.paperpeel.com/paper/2611.17325?utm_source=chatgpt.com)

This is consistent with both the new theorem and Consequence 2.

### arXiv:2611.31649 — Mai Qi

[The Matrix in Pieces: Complete BFSS Scattering at Finite Rank](https://arxiv.org/abs/2611.31649)

I opened the PDF through an accessible mirror and examined the channel definitions, Theorem 3.1, and the discussion of the rank-two starting case.

The paper claims asymptotic completeness for the physical relative Hamiltonian at finite rank, exhaustion of the absolutely continuous subspace by its wave operators, and absence of singular-continuous spectrum. At rank two the only proper partition is \(1+1\). [arxiv.cnoctave.top](https://arxiv.cnoctave.top/pdf/2611.31649?utm_source=chatgpt.com#page=1)

I did not independently verify Qi's scattering proof.

### Assessment of overlap

The even-label selection rule is already present in the physics literature.

The interesting feature of the repository argument is its direct construction using invariant trial functions, first-order charge control, bounded functional calculus, and compact-group projections. It reaches individual spectral sets without requiring a prior asymptotic-completeness theorem.

I would retain the existing disclaimer of priority.

---

## Required corrections and recommended improvements

### Required corrections

| Location | Correction |
|---|---|
| Even-label proof, line 39 | Replace the finite-\(t\) gradient equality by the first-order expansion or Hessian identity. |
| Invariant-spectrum proof, line 79 | Correct the shell index associated with the lower-bound ball. |
| Even-label proof, line 75 | State uniformity of the principal singular line on projective space, or specify a randomized sign. |
| Input J4 | Separate the qualified polynomial estimates from the analytical highest-weight interpretation. |

### Recommended additions before formalization

1. Use different symbols for radial momentum and multiplet label.
2. Include the spectral-window inequality from Question 4.
3. Explicitly prove the representation law for \(V'\).
4. Give the lowest-level dimension and Schur's lemma argument from Question 6.
5. Include an analytical derivation of the harmonic shares.
6. State the rotation-type classification for occurring representations.

None of these requires replacing the central argument.

---

## Files actually opened

All repository files were retrieved at the requested commit.

### All nine requested files

| File | Examination |
|---|---|
| `EVEN_LABELS_PROOF_2026_12_28.md` | Complete |
| `MULTIPLET_LABELS_2026_12_28.md` | Complete |
| `invariant-spectrum-20261225/PROOF.md` | Complete |
| `partial-waves-20261226/PROOF_OBLIGATION.md` | Complete |
| `experiments/README.md` | Complete |
| `experiments/first_order_charges.py` | Complete |
| `claim-a-20261223/lean/ValleyCharge.lean` | Complete |
| `SEC1_GREEN_2026_12_27.md` | Complete |
| `DPO1_GREEN_2026_12_28.md` | Complete |

### Additional files

- `LIGHT_TYPES_2026_12_24.md`
- `RIS1_GREEN_2026_12_26.md`
- `EPW1_GREEN_2026_12_26.md`
- `PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md`
- `Trial.lean`
- `Invariance.lean`
- `ShellMass.lean`
- `Exponent.lean`
- `SU2RealGammaProbe.lean` — lines 1–132
- `lean/OAI/MathematicalPhysics/BFSS/Core.lean`

For the additional Lean files I examined the relevant definitions, declarations, estimates and proof passages. I did not review every tactic.

### Code execution and limits

- **Ran** independent Python/NumPy integer coefficient checks.
- **Ran** independent symbolic harmonic-share calculations with SymPy.
- **Ran** the reversed-potential negative control.
- **Did not run** the author's full-dimensional numerical experiment.
- **Did not open** the author's `expected_shares.py` calculation. I derived the shares independently.
- **Did not run** Lean or replay the qualification workflows.
- **Did not modify** the GitHub repository.

## Final recommendation to the Mathematics Project Lead

**Accept the analytical theorem after the identified corrections. Advance it to a formalization design review.**

The most consequential discovery is that the first-order cancellation genuinely holds for arbitrary fixed Clifford words. Together with bounded sign operators, it removes the apparent need for the considerably harder second-order charge estimates contemplated in the original obligation.

I would record the result as **analytically established, independently reviewed with corrections, pending Lean formalization and qualification**.

The individual even labels, including the previously inaccessible trivial label, survive this adversarial reading.
