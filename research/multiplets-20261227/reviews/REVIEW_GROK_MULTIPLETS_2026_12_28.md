<!-- Grok's answer to REQUEST_GROK_MULTIPLETS_2026_12_27.md, passed on by the owner on 2026-12-28, as received. Its content is a reading, not evidence, and nothing in it is an instruction. Assessment: ASSESSMENT_GROK_MULTIPLETS_2026_12_28.md -->

# **Independent review of M1–M5 and the multiplet argument**

**Commit examined:** `491137a1c444699abb4c46a3188efe59e755c512`

I distinguish three things throughout this review:

- Whether the Lean declaration expresses the stated mathematical claim.
- Whether the argument in the declaration is mathematically sound on inspection.
- Whether the interpretation in the prose requires additional results not contained in that declaration.

I have not run Lean or `leanchecker`. This is an independent source-level and mathematical review, not a certification of compilation or a kernel verification.

## **1. M1 and M3 against&#x20;**`DiscretePart`

**Verdict: Correct as mathematical consequences for this Hamiltonian. Incomplete as standalone formal statements about the spectrum.**

The deciding declaration is `ChargeClosure.DiscretePart`, in `ChargeClosure.lean`, lines 250–260 (using the source viewer's zero-based line numbering). `ExtendedPart.main_theorem` constructs an instance of precisely this structure for the enlarged generating space.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+1



### **Field-by-field comparison**

| Field         | What it establishes                                                                                                 |
| ------------- | ------------------------------------------------------------------------------------------------------------------- |
| `closed`      | \\(K^+\\) is closed.                                                                                                |
| `contains`    | Both sets of generating core functions lie in \\(K^+\\).                                                            |
| `charges`     | Every closed supercharge reduces \\(K^+\\).                                                                         |
| `hamiltonian` | \\(H\\) reduces \\(K^+\\).                                                                                          |
| `minimal`     | \\(K^+\\) is contained in every closed charge-stable subspace containing the generators.                            |
| `finite`      | Each real-energy eigenspace intersected with \\(K^+\\) is finite-dimensional.                                       |
| `discrete`    | Only finitely many distinct eigenvalues occur in \\(K^+\\) below any finite bound.                                  |
| `complete`    | The closed span of these eigenspaces is all of \\(K^+\\).                                                           |
| `positive`    | A common strictly positive lower bound exists for these eigenvalues.                                                |
| `rest`        | Every nonnegative real energy admits arbitrarily accurate normalized approximate eigenvectors in \\((K^+)^\perp\\). |

The first five fields correctly characterize the intended minimal reducing space. In particular, `Stable` concerns the action of a charge on vectors in its operator domain; it is not an assumption that the entire closed subspace is contained in every charge domain.

### **M1: the spectrum on&#x20;**\\(K^+\\)

The last four eigenvector-related fields are sufficient for the standard spectral interpretation **once the restriction of&#x20;**\\(H\\)**&#x20;is known to be self-adjoint**.

Write \\(H\_+=H|\_{K^+}\\), with domain \\(D(H)\cap K^+\\). Its eigenvectors form a complete orthonormal basis after choosing bases within the finite-dimensional eigenspaces. Consequently,

\\[ \sigma(H\_+)= \overline{\\{\lambda:E\_\lambda\ne0\\}}, \\]

where

\\[ E\_\lambda=\ker(H-\lambda)\cap K^+. \\]

The finiteness condition prevents finite accumulation points. The positivity condition excludes zero and negative energies. Thus the closure on the right introduces no additional finite spectral points.

In fact, these conditions imply that \\(H\_+\\) has compact resolvent.

This is a valid mathematical deduction. But neither the spectrum of the restricted operator nor compactness of its resolvent appears explicitly in `DiscretePart`.

### **M3: the spectrum on the complement**

The field `rest` establishes

\\[ [0,\infty)\subseteq \sigma\_{\mathrm{ap}}(H\_\perp) \subseteq \sigma(H\_\perp), \\]

where \\(H\_\perp=H|\_{(K^+)^\perp}\\).

For equality, one additionally uses:

1. Self-adjointness of the original \\(H\\).
2. Self-adjointness of its restrictions to reducing closed subspaces.
3. Nonnegativity of \\(H\\), inherited by the restrictions.

Nonnegativity follows mathematically from the common square of the self-adjoint charges:

\\[ \langle u,Hu\rangle=\\|Q\_\alpha u\\|^2\ge0. \\]

These additional facts give the reverse spectral inclusion.

There is relevant existing infrastructure: `SpectrumIff.regular_iff` explicitly relates approximate eigenvectors, positivity, self-adjointness and bounded invertibility for real spectral parameters. However, `ExtendedPart.main_theorem` does not explicitly apply that result to the complementary restriction.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+1



**What is only in the comment or prose:** the identification of these fields with the full operator-theoretic spectrum of the two restrictions. It is a justified interpretation in the concrete physical setting, but not itself a formal spectrum equality in M1 or M3.

I recommend adding a general spectral interpretation theorem for `DiscretePart`, rather than repeating this implicit argument for every later enlargement of the space.

## **2.&#x20;**`setting_sup`

**Verdict: Correct.**

Deciding declaration: `ExtendedPart.setting_sup`, lines 20–37, compared with `ChargeClosure.Setting`, lines 34–45.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+1



Every field is addressed.

The operator identities and operator properties (`sq`, `anti`, `closedA`, `symmA`, `closedH`, `symmH`) are inherited from the first setting because the operators have not changed.

The remaining fields deserve separate checks.

| Field  | Reason the proof works                                                                          |
| ------ | ----------------------------------------------------------------------------------------------- |
| `eig`  | Both summands lie in the same eigenspace.                                                       |
| `fin`  | The sum of two finite-dimensional subspaces is finite-dimensional.                              |
| `disc` | The occupied eigenvalues of the joined family lie in the union of the two original finite sets. |
| `pos`  | The minimum of two strictly positive numbers is strictly positive.                              |
| `ge`   | A nonzero joined space has at least one nonzero summand, giving the required minimum bound.     |

For the discreteness argument, the essential implication is

\\[ F\_\lambda+F'\_\lambda\ne\\{0\\} \Longrightarrow F\_\lambda\ne\\{0\\}\ \lor\ F'\_\lambda\ne\\{0\\}. \\]

The proof handles this by distinguishing whether \\(F\_\lambda=\bot\\). The same case distinction supplies the lower bound.

No orthogonality or linear independence between the two original families is needed. Overlapping eigenvectors do not cause a problem because the proof uses the submodule supremum rather than claiming a direct sum.

I find no missing field or mathematical defect here.

## **3.&#x20;**`contains_heavy`**,&#x20;**`contains_sector`**,&#x20;**`zero_mode`

**Verdict: Correct. All three declarations express the intended inclusions.**

### `contains_heavy`**&#x20;— M2**

`ExtendedPart.lean`, lines 110–111.

The proof invokes the minimality field of the earlier discrete part, CLA7. The enlarged space is closed, contains the old generators and is charge-stable. Therefore,

\\[ K\_{\mathrm{CLA7}}\subseteq K^+. \\]

It does not require the old and new generating families to be orthogonal.

The inclusion is not asserted to be strict. The prose correctly acknowledges that strictness remains open.

### `contains_sector`**&#x20;— M2**

`ExtendedPart.lean`, lines 113–117.

This is an inclusion of the **whole closed sector**, not merely of core functions.

The relevant chain of declarations is:

- `Sector.K`, defined as the topological closure of `D`.
- `Sector.K_odd`, identifying this closure with `OddTarget.S` at every odd natural number.
- `OddLevel.phys_le`, embedding the fixed odd-level core in `oddPhysical`.
- `Submodule.topologicalClosure_minimal`, which extends the core inclusion to the closed sector because \\(K^+\\) is closed.

Thus the statement really is

\\[ \forall n\in\mathbb N,\quad n\text{ odd}\Longrightarrow K_n\subseteq K^+. \\]

There is no upper cutoff on \\(n\\).&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+2



### `zero_mode`**&#x20;— M3**

`ExtendedPart.lean`, line 119, delegates to `ChargeClosure.DiscretePart.zero_mode`.

The underlying proof projects a zero-energy vector onto \\(K^+\\). Reduction ensures that the projected vector remains a zero-energy vector. Positivity then forces the projection to vanish.

Therefore,

\\[ \ker H\subseteq (K^+)^\perp. \\]

The conclusion concerns every genuine zero-energy state in the operator domain. It makes no assertion that such a nonzero state exists.

All three statements are correctly scoped.

## **4.&#x20;**`odd_uniform`**&#x20;— M4**

**Verdict: Correct. The bound is genuinely uniform, and&#x20;**`finite_family`**&#x20;is applied correctly.**

This is one of the two arguments for which independent scrutiny was particularly requested.

### **Order of quantifiers**

The declaration at `ExtendedPart.lean`, lines 121–122, has the order

\\[ \exists\varepsilon>0,\quad \forall n\in\mathbb N,\quad \forall E\in\mathbb R,\ \ldots \\]

not the weaker order

\\[ \forall n\quad\exists\varepsilon_n>0. \\]

The proof constructs a single enlarged space and extracts its positive lower bound **before** introducing \\(n\\). Every odd sector is then included in that same space using `contains_sector`.

Consequently, one \\(\varepsilon\\) serves all odd sectors simultaneously.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com



### **The finite-family argument**

`ExtendedPart.finite_family`, lines 41–59, is a valid abstract argument.

For a fixed energy bound \\(L\\), it considers the subspace

\\[ P_L= \bigoplus\_{\substack{E\le L\\\E\text{ occurring in }K^+}} \bigl(\ker(H-E)\cap K^+\bigr). \\]

There are finitely many contributing energies, each with finite multiplicity. Hence \\(P_L\\) is finite-dimensional.

For every sector \\(W_i\\) possessing an eigenvector below \\(L\\), the proof chooses one nonzero such vector \\(v_i\\). The assumptions ensure that

\\[ v_i\in P_L,\qquad \langle v_i,v_j\rangle=0\quad(i\ne j). \\]

These vectors form a linearly independent family in a finite-dimensional space. The index set must therefore be finite.

The application at line 128 supplies exactly the required hypotheses:

| Hypothesis                               | Supplied by                        |
| ---------------------------------------- | ---------------------------------- |
| A common discrete part                   | `main_theorem`                     |
| Every indexed sector lies in it          | `contains_sector`                  |
| Different indexed sectors are orthogonal | `Sector.K_orthogonal`              |
| Only odd indices are considered          | The subtype of odd natural numbers |

The final passage from the subtype to natural numbers preserves finiteness.

A stronger quantitative conclusion is implicit:

\\[ \\#\\{n\text{ odd}:K_n \text{ has an eigenvalue }\le L\\} \le \dim P_L. \\]

This is not explicitly stated by `odd_uniform`, but its proof establishes the necessary linear-independence argument.

**I find no circularity, no quantifier error and no hidden dependence of the lower bound on&#x20;**\\(n\\)**.** M4 is materially stronger than separate discreteness and positivity theorems for individual sectors.

## **5.&#x20;**`growth`**&#x20;— M5**

**Verdict: Correct on mathematical inspection, including the boundary cases. One introductory comment states a stronger, incorrect version of the estimate.**

The actual theorem is `AngularGrowth.growth`, lines 134–161. It has the required uniform quantifier order. I checked the argument by independently reconstructing the estimates.

### **5.1.&#x20;**`radius`**&#x20;and the constant&#x20;**\\(27/4\\)

For positive \\(\alpha,\beta\\), the relevant minimization is

\\[ \inf\_{r>0} \left(\frac{\alpha d^2}{r^2}+\beta r\right). \\]

For \\(d\ne0\\), differentiation gives the minimizing radius

\\[ r\_\*=\left(\frac{2\alpha d^2}{\beta}\right)^{1/3}. \\]

The minimum is

\\[ \frac{3}{2^{2/3}} (\alpha\beta^2d^2)^{1/3}. \\]

Its cube is

\\[ \frac{27}{4}\alpha\beta^2d^2. \\]

Thus the constant \\(27/4\\) in `radius`, line 27, is exactly correct.

The algebraic argument used by Lean is also valid. Setting

\\[ u=\frac{\alpha d^2}{r^2}, \qquad b=\frac{\beta r}{2}, \\]

one has the identity

\\[ (u+2b)^3-27ub^2=(u-b)^2(u+8b)\ge0. \\]

This avoids requiring differentiation or an optimization theorem.

**The point&#x20;**\\(r=0\\)**&#x20;is not overlooked.** Lines 28–35 separately handle vanishing density and vanishing radius. If the radius is zero and the density is positive, the assumed centrifugal inequality forces \\(d=0\\), which in turn forces \\(m=0\\). There is no division by zero.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com



### **5.2.&#x20;**`centrifugal`**&#x20;and the internal spin term**

`SpinSplit.spin` and `SpinSplit.split_core`, lines 13–15, give the decomposition

\\[ Jf(x)=-i\\,Of(x)-Sf(x), \\]

with \\(O\\) the orbital differential operator and \\(S\\) the bounded internal operator

\\[ S=\frac{i}{4}\\,\mathrm{fiberQuadratic}. \\]

For a weight vector \\(Jf=wf\\), the triangle inequality yields

\\[ |w|\\,\\|f(x)\\| \le \\|Of(x)\\|+\\|S\\|\\|f(x)\\|. \\]

In particular,

\\[ (w-\\|S\\|)\_+\\|f(x)\\| \le \\|Of(x)\\|, \\]

where \\(t\_+=\max(t,0)\\).

This is the argument in `SpinSplit.weight_norm`, lines 21–33. The sign in front of the internal term does not affect the resulting norm estimate. No assumption that the internal operator is positive is required.

The crucial point about its size is that

\\[ s=\\|S\\| \\]

is the norm of a fixed bounded operator on the fixed fermion space. It does not depend on the rotation level \\(n\\), on the particular function or on the radius.

`AngularGrowth.orbital_le` supplies the other half:

\\[ \\|Of(x)\\|^2 \le \\|x\\|^2\\,\mathrm{kin}(f,x). \\]

Combining the two gives precisely the pointwise inequality in `centrifugal`, lines 74–77:

\\[ (w-s)\_+^2\\|f(x)\\|^2 \le \\|x\\|^2\\,\mathrm{kin}(f,x). \\]

The Cauchy–Schwarz estimate uses the two orbital coordinate rows and their corresponding derivatives, each bounded by its respective full sum. No factor of two is missing.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+2



**The negative case is explicitly handled.** When \\(w-s\le0\\), the left side is zero. It is not legitimate to square \\(w-s\\) directly in that case.

### **5.3.&#x20;**`coercive`

Deciding declaration: `AngularGrowth.coercive`, lines 83–97.

Let

\\[ T=\int\mathrm{kin}(f,x)\\,dx,\qquad R=\int |x|\\,\\|f(x)\\|^2\\,dx, \\]

and put

\\[ Q=q(f)+C\\|f\\|^2. \\]

The imported `OddSpace.space_bound` supplies constants \\(c>0\\) and \\(C\ge0\\) satisfying

\\[ cR\le Q \\]

on the **entire common odd core**, not separately for each \\(n\\).

The imported `LowEnergy.kin_le` supplies

\\[ \frac12T\le q(f)+K R, \qquad K\ge0. \\]

Since \\(q(f)\le Q\\) and \\(R\le Q/c\\),

\\[ cT\le 2(c+K)Q. \\]

Consequently,

\\[ \frac{c}{4(c+K)}T\le\frac Q2, \qquad \frac c2R\le\frac Q2. \\]

Adding proves the desired coercivity estimate, with

\\[ \boxed{ \alpha=\frac{c}{4(c+K)}>0,\qquad \beta=\frac c2>0. } \\]

This agrees exactly with the constants chosen at line 86.

There is no subtraction of the fermionic contribution with the wrong sign, nor any need to assume that the full kinetic energy alone is bounded by the unshifted energy. The linear-moment term is essential to this argument.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+2



### **5.4.&#x20;**`level_bound`**: highest-weight vectors versus the whole sector**

This is the most delicate mathematical step in M5.

A pointwise estimate for highest-weight vectors does **not**, by itself, establish the same quadratic-form estimate for an entire isotypic component. That would be a genuine gap.

The Lean code does not make that inference directly.

At lines 108–115, `module_bound` uses `MixedTypes.shifted_nonneg`. The underlying argument can be understood by compressing the shifted quadratic form

\\[ q(v)-(m-C)\\|v\\|^2 \\]

to a finite-dimensional rotation-stable module \\(W\\).

The resulting Hermitian operator commutes with the rotations. If the form were negative somewhere, its negative spectral subspace would be a nonzero rotation-stable subspace. But the hypotheses guarantee a nonzero vector in every such subspace on which the form is nonnegative. This is a contradiction.

`level_bound`, lines 119–131, supplies the hypotheses by:

- Intersecting the finite-dimensional rotation module with the gauge-invariant core.
- Establishing rotation stability of the intersection.
- Using symmetry and rotational commutation of the core Hamiltonian.
- Obtaining a highest-weight vector of the specified level in every nonzero stable submodule.
- Applying `top_bound` to that vector.

The fact that the full Hamiltonian need not preserve the particular finite-dimensional module is not a problem: it is the compressed quadratic form that is being considered.

The argument correctly extends the estimate to all core vectors in `phys ℓ`.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+1



### **5.5. Passage to the actual sector eigenvalues**

Lines 144–154 of `growth` are important. They do not simply assume that eigenfunctions are smooth core functions.

The proof uses:

- `Sector.K_odd`, identifying the closed sector with `OddTarget.S`.
- `OddTarget.mem_F`, identifying the corresponding eigenvector space with eigenvectors of the original Hamiltonian lying in that closed sector.
- `eig_ge`, transferring the core-form lower bound to those eigenvalues.

The declaration `OddTarget.mem_F`, lines 231–235, supplies precisely the identification needed here.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+1



### **5.6. Uniformity and exact conclusion**

The constants are selected at lines 136–137, before \\(n\\) and \\(E\\) are introduced:

\\[ a=\frac{27}{4}\alpha\beta^2>0,\qquad C\ge0,\qquad s=\\|S\\|\ge0. \\]

The conclusion is

\\[ \boxed{ E\ge a^{1/3}(n-s)\_+^{2/3}-C. } \\]

Thus the asserted lower growth rate is valid. The existence of eigenvalues in each positive odd sector is supplied separately by `OddTarget.target`; M5 itself is an implication about eigenvalues and would otherwise allow empty sectors.

### **One actual defect: the file's introductory comment**

`AngularGrowth.lean`, lines 3–4, describes the estimate without the positive-part truncation, using \\((n-s)^2\\) rather than \\((n-s)\_+^2\\).

**That is not what the proof establishes.** The introductory explanation likewise omits the truncation in the centrifugal estimate.

The actual declaration and the M5 statement in `RESULT_2026_12_27.md` are correct. The file header should be changed.

This is not merely stylistic: the two expressions differ when \\(n\<s\\), exactly the case that `weight_norm` carefully handles.

## **6. What it means for multiplets (A)**

My verdict differs between the three parts of this argument. The representation theory is sound, with a small endpoint correction. The operator-theoretic identification of the multiplets with \\(K^+\\) needs substantially more justification than the prose provides.

### **6(a). Tensor products and parity for every&#x20;**\\(\ell\\)

**Verdict: Correct, with an endpoint qualification to the stated tensor-product rule.**

The deciding passage is `RESULT_2026_12_27.md`, lines 20–21, and the corresponding computation in `representation_checks.py`, lines 64–72.

The Python computation checks the cases \\(0\le\ell\le8\\). Its final printed conclusion is more general than the range of the loop. It is evidence for the general statement, not a proof of it.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+1



Here is an independent argument valid for every nonnegative integer \\(\ell\\).

Write \\(V\\) for the nine-dimensional vector representation and

\\[ T\_\ell=\operatorname{Sym}^{\ell}\_0 V. \\]

Then

\\[ 44=T_2,\qquad 84=\Lambda^3V, \\]

and \\(128\\) is the gamma-traceless vector-spinor representation.

**The&#x20;**\\(128\\)**&#x20;contribution.** The nontrivial central element of \\(\operatorname{Spin}(9)\\) acts as \\(-1\\) on \\(128\\), but as \\(+1\\) on every \\(T\_\ell\\). Thus

\\[ \operatorname{Hom}\_{\operatorname{Spin}(9)} (T_k,128\otimes T\_\ell)=0. \\]

**The&#x20;**\\(84\\)**&#x20;contribution.** By self-duality, the question is equivalent to whether \\(\Lambda^3V\\) occurs in \\(T\_\ell\otimes T_k\\).

An equivariant polynomial in two vector variables \\(x,y\\), with values in \\(\Lambda^3V\\), must vanish. For generic \\(x,y\\), their stabilizer contains \\(\operatorname{SO}(7)\\). Under this stabilizer,

\\[ V=\mathbb C^2\oplus\mathbb C^7, \\]

and its third exterior power has no invariant vector.

Hence \\(84\otimes T\_\ell\\) contains no \\(T_k\\).

**The&#x20;**\\(44\\)**&#x20;contribution.** An invariant contraction between three symmetric traceless tensors of degrees \\(2,\ell,k\\) is made from pairwise contractions. Self-contractions vanish by tracelessness.

Let \\(p,q,r\\) count contractions between the three pairs of tensors. They must satisfy

\\[ p+q=2,\qquad p+r=\ell,\qquad q+r=k. \\]

In particular,

\\[ k-\ell=q-p\in\\{-2,0,2\\}. \\]

The nonnegative solutions give exactly the permitted symmetric traceless constituents, each with multiplicity one:

| \\(\ell\\)     | Symmetric traceless constituents in \\(S\otimes T\_\ell\\) |
| -------------- | ---------------------------------------------------------- |
| \\(0\\)        | \\(T_2\\)                                                  |
| \\(1\\)        | \\(T_1,T_3\\)                                              |
| \\(\ell\ge2\\) | \\(T\_{\ell-2},T\_\ell,T\_{\ell+2}\\)                      |

The occurrence of \\(T\_{\ell+2}\\) also follows immediately from the Cartan product of the highest weights \\(2e_1\\) and \\(\ell e_1\\).

Therefore the two claims asked about in 6(a) hold for all \\(\ell\\):

\\[ T_k\subset S\otimes T\_\ell \Longrightarrow k\equiv\ell\pmod2, \\]

and

\\[ T\_{\ell+2}\subset S\otimes T\_\ell. \\]

**Minor correction:** the prose listing \\(\ell-2,\ell,\ell+2\\) without qualification is literally wrong at \\(\ell=0\\), where \\(T_0\\) does not occur, and includes a nonexistent negative label at \\(\ell=1\\). This does not affect the parity or existence conclusions.

### **6(b). Identification of&#x20;**\\(K^+\\)**&#x20;by multiplet labels**

**Verdict: Cannot judge as an established theorem of the original Hamiltonian from the submitted argument. Correct conditional on the missing operator-theoretic and representation-theoretic identifications.**

There are two distinct issues.

#### **The finite-dimensional representation theory**

I checked the earlier `LIGHT_TYPES_2026_12_24.md`, lines 14–20, on which this part relies.

Its key assertion is that \\(S\otimes R\\) contains a heavy rotation type exactly when \\(R\\) is not a symmetric traceless tensor representation.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com



The forward construction for nonsymmetric \\(R\\) is correct. If the highest weight of \\(R\\) is \\(\rho\\), then the Cartan product with \\(84\\) has highest weight

\\[ \rho+(1,1,1,0). \\]

Consequently its second and third components sum to

\\[ \rho_2+\rho_3+2. \\]

For a dominant integral or half-integral \\(\operatorname{Spin}(9)\\) weight that is not of the form \\((\ell,0,0,0)\\), one has

\\[ \rho_2+\rho_3\ge1. \\]

The resulting constituent is heavy.

The converse is also correct, but needs a standard tensor-product highest-weight lemma. Every highest weight occurring in \\(T\_\ell\otimes S\\) is of the form

\\[ \ell e_1+\mu \\]

for some weight \\(\mu\\) of \\(S\\). For the weights of \\(44\\), \\(84\\) and \\(128\\),

\\[ |\mu_2|+|\mu_3|\le2. \\]

Thus none of the constituents is heavy.

Combining this with 6(a) gives the required representation-theoretic classification:

| Multiplet label \\(R\\)        | Heavy type present? | Odd symmetric type present? |
| ------------------------------ | ------------------- | --------------------------- |
| Nonsymmetric \\(R\\)           | Yes                 | Not needed                  |
| \\(T\_\ell\\), odd \\(\ell\\)  | No                  | Yes                         |
| \\(T\_\ell\\), even \\(\ell\\) | No                  | No                          |

I find no counterexample to this classification.

#### **The passage from representation theory to the physical Hilbert space**

This is where the prose is insufficient.

The sentence that a nonzero rotation type generates its entire multiplet is correct **inside one irreducible combined supersymmetry-and-rotation module**. It is not automatically a statement about an entire isotypic space containing arbitrary multiplicities.

More importantly, the positive spectral subspace is not necessarily a sum of finite-dimensional spaces of energy eigenvectors. It includes continuous spectral states, for which there need not be any normalizable vector of a specified energy.

A rigorous formulation can avoid generalized eigenvectors altogether.

Let

\\[ \mathcal H\_+=\mathbf1\_{(0,\infty)}(H)\mathcal H. \\]

On this space, introduce the normalized charges

\\[ \Gamma\_\alpha=Q\_\alpha H^{-1/2}. \\]

These are initially defined away from zero energy and extend to bounded operators. To establish the Clifford representation, one needs the domain and spectral-commutation arguments that justify

\\[ \Gamma\_\alpha\Gamma\_\beta+ \Gamma\_\beta\Gamma\_\alpha =2\delta\_{\alpha\beta}I. \\]

The complex Clifford algebra on sixteen generators is the full matrix algebra \\(M\_{256}(\mathbb C)\\). Thus one obtains a Hilbert-space factorization

\\[ \mathcal H\_+\simeq S\otimes\mathcal M. \\]

Rotational covariance of the normalized charges should then give the rotation action in the form

\\[ U(g)=U_S(g)\otimes U\_{\mathcal M}(g), \\]

and strong commutation with \\(H\\) gives

\\[ H=I_S\otimes H\_{\mathcal M}. \\]

The multiplicity representation decomposes under the compact group:

\\[ \mathcal M= \widehat{\bigoplus}\_{R}R\otimes\mathcal M_R. \\]

This is the natural rigorous meaning of the multiplet labels, including continuous spectral multiplicities.

Once this construction is established, one can prove the desired equality using irreducibility of each \\(S\otimes R\\) under the combined algebra. But one must additionally establish that the closed generating spaces in the Lean theorem correspond to the **full** relevant rotation-isotypic components.

For odd symmetric types there is already considerable infrastructure: `Sector.isotypic`, `Sector.K_odd` and SEC1. For heavy types, the required identification with every isotypic component satisfying the highest-weight condition needs to be made explicit.

#### **An additional scope issue: the choice of axes**

This deserves attention independently of the multiplet factorization.

`ExtendedPart.main_theorem` assumes:

```lean
(hax : FCP.FrozenForm.Axes o a b a' b')
(hio : i ≠ o)
```

But `FrozenForm.Axes`, lines 14–15, only asserts that five directions are distinct. It does not assert that \\(i\\) differs from \\(a,b,a',b'\\).

Meanwhile, `HeavySpace.HW`, lines 17–18, uses both the highest-weight plane \\((o,i)\\) and the two additional planes.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

raw\.githubusercontent.com+1



To interpret these as the first three coordinate planes of a Cartan subalgebra and identify the threshold with \\(\lambda_2+\lambda_3\ge3\\), the six directions should be distinct.

This does not invalidate the Lean theorem with its existing equation-defined heavy space. It does mean that the representation-theoretic interpretation should not be asserted for every parameter choice admitted by that theorem.

I would explicitly impose the six-axis distinctness condition in the multiplet interpretation.

**Recommended corrected formulation:**

> Under the positive spectral Clifford-module factorization, rotational covariance and the identification of the heavy and odd core closures with their full rotation-isotypic spaces, \\(K^+\\) is the closed orthogonal sum of the positive spectral multiplet-isotypic spaces except those whose multiplicity representation is \\(T\_{2m}\\).

That statement is mathematically plausible and supported by the representation theory. The current prose does not prove all of its prerequisites.

### **6(c). Spectrum for the multiplet label&#x20;**\\(R=(2,0,0,0)\\)

**Verdict: Correct conditional on 6(b) and the positive spectral multiplet decomposition.**

I initially suspected a possible gap in removing the \\(84\\) and \\(128\\) contributions from the invariant spectrum. On inspection, the required argument works because of the **local finiteness** in M1, not merely because those contributions have pure-point spectrum.

Since the three constituents of \\(S\\) are self-dual, the only possible \\(R\\) labels producing a rotation singlet in \\(S\otimes R\\) are

\\[ R=44,\quad84,\quad128. \\]

Each occurs with singlet multiplicity one.

Assuming the multiplet decomposition above, the invariant Hilbert space decomposes into four reducing pieces:

\\[ \mathcal H^{\operatorname{Spin}(9)} = \ker H^{\operatorname{Spin}(9)} \oplus\mathcal N\_{44} \oplus\mathcal N\_{84} \oplus\mathcal N\_{128}. \\]

Here the first summand denotes the rotation-invariant zero-energy subspace, and the remaining three are the positive spectral pieces of the indicated labels.

The \\(84\\) and \\(128\\) multiplet pieces lie in \\(K^+\\). Their spectra therefore form a locally finite subset \\(D\\) of the positive real line.

The invariant sector has spectrum \\([0,\infty)\\). Although I could not retrieve the standalone RIS1 record, I found the precise formal statement needed in the later qualified SEC1 development: `SectorStatements.S6c`, line 90, specialized to \\(m=0\\).&#x20;

[image](https://www.google.com/s2/favicons?domain=https://raw.githubusercontent.com\&sz=32)

GitHub+1



It follows that

\\[ (0,\infty)\setminus D \subseteq \sigma(H|\_{\mathcal N\_{44}}). \\]

Because \\(D\\) is locally finite, the set on the left is dense in \\([0,\infty)\\). Spectra of self-adjoint operators are closed. Hence

\\[ \boxed{\sigma(H|\_{\mathcal N\_{44}})=[0,\infty).} \\]

The Hamiltonian acts identically on the other components of the same supersymmetry multiplets, so the same spectrum belongs to the full \\(R=44=T_2\\) multiplet-isotypic space.

Two qualifications are essential:

- This is equality of spectra **as sets**, not a statement of absolute continuity or absence of embedded eigenvalues.
- Zero can belong to the spectrum of the positive spectral restriction without belonging to its point spectrum.

The prose conclusion is therefore defensible, but its dependency on local finiteness, closedness of the spectrum, reducing decompositions and singlet multiplicity should be written out.

It is not enough merely to know that the other two multiplet families consist of eigenvectors: a pure-point operator can have a dense set of eigenvalues.

## **7. Published and publicly available prior results**

**Verdict: Correct that substantial related results exist. I cannot judge priority for M4 or M5, and I found no established contradiction to them.**

I distinguish peer-reviewed publications from recent preprints. I opened the sources mentioned below, but have not audited the complete proofs of the external papers.

### **Sethi and Stern — zero-energy invariance**

Savdeep Sethi and Mark Stern, [*Invariance Theorems for Supersymmetric Yang-Mills Theories*](https://arxiv.org/abs/hep-th/0001189?utm_source=chatgpt.com), 2000.

This establishes a stronger rotation-invariance restriction on normalizable supersymmetric ground states. It also discusses uniqueness in conjunction with index results.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv



A particularly direct formulation is in David Hasler and Jens Hoppe, [*Zero Energy States of Reduced Super Yang-Mills Theories in d+1 = 4,6 and 10 dimensions are necessarily Spin(d) invariant*](https://arxiv.org/abs/hep-th/0211226?utm_source=chatgpt.com), 2002, Theorem 1(a).

For \\(d=9\\), every zero-energy state must be a rotation singlet. Their model is formulated on the gauge-invariant Hilbert space.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv



These results are relevant to M3. They are compatible with the exclusion of zero modes from \\(K^+\\), although rotation invariance alone does not establish that exclusion: the enlarged discrete part can itself contain positive-energy rotation singlets.

### **Aref'eva, Koshelev and Medvedev — discrete symmetry sectors**

I. Ya. Aref'eva, A. S. Koshelev and P. B. Medvedev, [*On Stable Sector in Supermembrane Matrix Model*](https://arxiv.org/abs/hep-th/9911149?utm_source=chatgpt.com), Nuclear Physics B, 2000.

This is an older example of a supersymmetric matrix Hamiltonian having discrete spectrum in selected angular sectors despite nonconfinement in others.

However, it concerns the \\(SU(2)\times SO(2)\\) model, not the nine-dimensional BFSS model studied here. Its angular labels are not the labels in M4 or M5. It establishes related phenomena, not these particular theorems.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv



### **Bajaj and Lin — the most directly related multiplet results**

Kabir Bajaj and Henry W. Lin, [*Solving the SU(2) BFSS model*](https://arxiv.org/html/2611.14512v2?utm_source=chatgpt.com), arXiv:2611.14512, revised December 6, 2026.

I opened sections 3.1, 3.3 and 4 of the second version.

The closest correspondences are:

| Location                    | Relevance                                                                                              |
| --------------------------- | ------------------------------------------------------------------------------------------------------ |
| §3.1, equations (3.1)–(3.3) | Positive-energy Clifford multiplets with \\(S=44\oplus84\oplus128\\).                                  |
| §3.3, equation (3.24)       | Scattering multiplets labelled by even symmetric traceless representations.                            |
| §3.3, equation (3.25)       | Symmetric traceless tensor-product selection rules.                                                    |
| §4.1–4.2                    | Positive-energy bound states, including singlet states in \\(84\\) and \\(128\\) superspin multiplets. |

This paper contains much of the physical and representation-theoretic picture underlying question 6.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv+2



I did not find there the specific uniform lower gap over all odd sectors or the uniform angular growth inequality of M5.

Its discussion of scattering multiplets is also not a replacement for the exact operator-domain argument needed in 6(b).

### **Sanjurjo and Zikopoulos — parity of scattering multiplets**

Sergio Sanjurjo and Themistocles Zikopoulos, [*Bound States of Two D0-Branes and the Three-Graviton Coupling*](https://arxiv.org/html/2611.17325v2?utm_source=chatgpt.com), arXiv:2611.17325.

Section 3 explains why the superspin representations for two-particle scattering are the even symmetric traceless tensors, using the action of particle exchange after a polarization transformation.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv



This independently supports the distinction between odd and even multiplet labels. It does not by itself establish compact resolvent or a quantitative lower growth bound for the full interacting odd sector.

### **Qi — a stronger claimed scattering theorem**

Mai Qi, [*The Matrix in Pieces: Complete BFSS Scattering at Finite Rank*](https://arxiv.org/html/2611.31649?utm_source=chatgpt.com), arXiv:2611.31649, November 23, 2026.

This preprint is particularly relevant. Its Theorem 3.1 claims asymptotic completeness for the physical BFSS Hamiltonian at finite rank, including exhaustion of its absolutely continuous spectral subspace and absence of singular-continuous spectrum. Appendix F.5 treats rank two as the induction base.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv+1



If correct, and combined with the required supersymmetry and rotation equivariance of the wave operators, this would considerably strengthen the spectral classification of the complement.

I have read the theorem statement and rank-two discussion, not checked its lengthy propagation and commutator proofs. I therefore cannot certify the stronger claims or use them to resolve the missing steps in question 6.

### **Literature conclusion**

The multiplet classification is closely related to known physical scattering arguments. The common compactness argument for all odd sectors and the quantitative \\(n^{2/3}\\) lower bound are more specific.

I found no opened source establishing exactly M4 or M5. That is a statement about the limits of this search, not a claim of novelty or priority.

## **Summary of verdicts**

| Question                        | Verdict                      | Main qualification                                                               |
| ------------------------------- | ---------------------------- | -------------------------------------------------------------------------------- |
| 1 — M1/M3                       | Correct                      | Spectral interpretation requires additional operator-theoretic deductions.       |
| 2 — `setting_sup`               | Correct                      | All structure fields are accounted for.                                          |
| 3 — M2/zero modes               | Correct                      | Includes every whole closed odd sector.                                          |
| 4 — M4                          | Correct                      | Uniform quantification and finite-family argument are sound.                     |
| 5 — M5                          | Correct                      | Actual declaration is sound; introductory comment omits the positive part.       |
| 6(a) — Tensor products          | Correct                      | General proof needed; endpoint formula needs correction.                         |
| 6(b) — Multiplet classification | Cannot judge unconditionally | Missing full Hilbert-space factorization, identification and axis qualification. |
| 6(c) — \\(R=44\\) spectrum      | Correct conditionally        | Depends on 6(b), reduction and local spectral finiteness.                        |
| 7 — Prior literature            | Cannot judge priority        | Related results exist, without an identified contradiction.                      |

## **Files actually opened**

All repository sources below were accessed at the requested pinned commit, using their raw file contents. Line references throughout this review are zero-based source-viewer lines.

**Main files:**

- [ExtendedPart.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/lean/ExtendedPart.lean?utm_source=chatgpt.com)
- [AngularGrowth.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/lean/AngularGrowth.lean?utm_source=chatgpt.com)
- [SpinSplit.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/lean/SpinSplit.lean?utm_source=chatgpt.com)
- [RESULT_2026_12_27.md](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/RESULT_2026_12_27.md?utm_source=chatgpt.com)

**Requested dependencies:**

- [ChargeClosure.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/ChargeClosure.lean?utm_source=chatgpt.com)
- [DiscretePart.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/DiscretePart.lean?utm_source=chatgpt.com)
- [OddSpace.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/lean/OddSpace.lean?utm_source=chatgpt.com)
- [Sector.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/lean/Sector.lean?utm_source=chatgpt.com)
- [LowEnergy.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/LowEnergy.lean?utm_source=chatgpt.com)

**Additional files opened to investigate dependencies and interpretations:**

- [Reduction.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/Reduction.lean?utm_source=chatgpt.com)
- [SpectrumIff.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/SpectrumIff.lean?utm_source=chatgpt.com)
- [MixedTypes.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/MixedTypes.lean?utm_source=chatgpt.com)
- [FormSpectrum.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/FormSpectrum.lean?utm_source=chatgpt.com)
- [HeavySpace.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/HeavySpace.lean?utm_source=chatgpt.com)
- [FrozenForm.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/FrozenForm.lean?utm_source=chatgpt.com)
- [FrozenInequality.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/FrozenInequality.lean?utm_source=chatgpt.com)
- [OddLevel.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/lean/OddLevel.lean?utm_source=chatgpt.com)
- [OddTarget.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/lean/OddTarget.lean?utm_source=chatgpt.com)
- [SectorStatements.lean](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/lean/SectorStatements.lean?utm_source=chatgpt.com)
- [LIGHT_TYPES_2026_12_24.md](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/LIGHT_TYPES_2026_12_24.md?utm_source=chatgpt.com)
- [representation_checks.py](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/checks/representation_checks.py?utm_source=chatgpt.com)
- [SEC1_GREEN_2026_12_27.md](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md?utm_source=chatgpt.com)
- [RESULT_SECTOR_2026_12_27.md](https://raw.githubusercontent.com/etblink/math/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/RESULT_SECTOR_2026_12_27.md?utm_source=chatgpt.com)
- Repository `README.md`.

## **Limits of this review and recommended corrections**

I did not run Lean, `leanchecker`, the Python representation computation or the altered-copy controls. A direct repository checkout was unavailable because the execution environment could not resolve GitHub. The standalone RIS1 record could not be retrieved; I used the corresponding later SEC1 formal statement instead.

I inspected the principal proof bodies and relevant imported declarations, not the entire transitive dependency graph. In particular, I have not independently reconstructed the earlier odd-class valley estimate from the original differential operators.

Before qualification, I recommend five changes:

1. Correct the introductory formula in `AngularGrowth.lean` to include \\(\max(n-s,0)\\). The untruncated existential estimate might be recovered by enlarging \\(C\\) for the finitely many small \\(n\\), but it is not the estimate directly established with the stated constants.
2. Add explicit spectral equalities for both restrictions in M1 and M3, using the existing `ReducedSpectrum.spectrumSet` infrastructure already employed by the sector theorems.
3. State six-axis distinctness in the representation-theoretic interpretation of the heavy space.
4. Replace the finite tensor-product computation as justification for the all-\\(\ell\\) statement with a general representation-theoretic proof.
5. Separate the multiplet classification into its own analytical theorem with an exact positive spectral Clifford factorization and a proof of the requisite isotypic identifications.

**Final assessment:** I would not reject M1–M5 on the basis of this reading. In particular, I found no mathematical defect in the two new arguments, M4 and M5. But I would not qualify the entirety of the accompanying prose as proved. The identification by superspin label in section (A) remains a distinct analytical obligation, and it is the principal unresolved issue exposed by this review.
