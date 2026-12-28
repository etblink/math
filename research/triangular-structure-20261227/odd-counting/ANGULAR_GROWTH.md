# A uniform angular-momentum lower bound

2026-12-27. A (analytical, unreviewed) using the SEC1/ODS1 sources. The new exponent is not qualified. All norms and form normalizations refer to the paired, massless, relative SU(2) model in the tested tree.

## Claim

There exist constants $A>0$, $C\ge0$, $s\ge0$, independent of positive odd $n$, such that the lowest eigenvalue $a_n$ in $K_n$ obeys

$$
a_n+C \ge A\,(\max(n-s,0))^{2/3}.
$$

Consequently if $a_n\le B$, then $n\le s+((B+C)/A)^{3/2}$ when $B\ge0$. This is a bound on the degree, with no assumption that the minima are monotone in degree. It does not bound the multiplicity at a given degree by itself.

## 1. Common coercive form comparison

On the core let $q(f)=M.\mathrm{coreForm}(f)$, $N=\|f\|_2^2$, $T=\int|\nabla f|^2$, $R=\int |x|\,|f|^2$, and $P=\int V(x)|f|^2$. For all $f\in\mathrm{oddPhysical}$,

$$
cR\le Q,\qquad \tfrac12 T+P\le q(f)+K R\le (1+K/c)Q,\qquad Q=q(f)+CN,
$$

where $c>0,C\ge0$ are the same constants from `OddSpace.space_bound` and $K\ge0$ is the original global fermion-field coefficient from `LowEnergy.kin_le` and `ValleyBound.coreForm_density`. The second inequality with $P$ kept follows by the same one-line integration of the field lower bound and the form decomposition. In particular $T$ is the ordinary Euclidean gradient squared, by `ValleyForm.kin_eq` and `LowEnergy.gradient_sq`, and $P\ge0$ by `ColourNet.V_nonneg`.

Average the two lower bounds for $Q$:

$$
Q\ge \alpha T+\beta R+\eta P,\qquad
\alpha=\frac{c}{4(c+K)},\quad\beta=\frac c2,\quad\eta=\frac{c}{2(c+K)}.
\tag{1}
$$

All three coefficients are positive. This is a new convenient comparison; it uses the same old confinement proof. There is no new proof of the slice estimate.

## 2. The centrifugal estimate on highest-weight vectors

Use the actual rotation generator $J_{87}$, with no change of angular-momentum normalization. `SliceTypeBound.rot_eq` (for distinct axes) and `CoreEstimate.rotation_apply` give

$$
J_{87}f(x)=-i\sum_{a=1}^3(x_{8a}\partial_{7a}-x_{7a}\partial_{8a})f(x)+S f(x)
$$

where $S=-i\,\mathrm{fiberQuadratic}(M,8,7)/4$ acts only on the finite-dimensional fermion fibre. Indices 8 and 7 here match the Lean axes, with colour index relabeled from 0,1,2 to 1,2,3. Fix $s=\|S\|_{\mathrm{op}}<\infty$. For a highest-weight core function $f$ of positive odd degree $n$, the equation is $J_{87}f=n f$ exactly (`OddLevel.single_iff` and the definition HW). The pointwise reverse triangle inequality and Hilbert-space Cauchy-Schwarz show

$$
d\,|f(x)|\le |(n-S)f(x)|\le |x|\,|\nabla f(x)|,\qquad d=\max(n-s,0).
$$

At $x=0$ no division is needed. For almost every $x\ne 0$ square and divide by $|x|^2$. When $d>0$ this proves the needed inverse-square moment is finite. When $d=0$ use the trivial zero lower bound. Equation (1) thus yields

$$
q(f)+CN\ge\int \left(\frac{\alpha d^2}{r^2}+\beta r\right)|f|^2\,dx,\quad r=|x|.
$$

For $d>0$, elementary minimization over $r>0$ gives the minimum at $r=(2\alpha d^2/\beta)^{1/3}$, with value $3(\alpha\beta^2/4)^{1/3}d^{2/3}$. For $d=0$ the infimum is zero. Equivalently the same inequality follows by the three-term arithmetic-geometric mean applied to $\alpha d^2/r^2,\beta r/2,\beta r/2$. Thus with

$$
A=3(\alpha\beta^2/4)^{1/3}
$$

the required form lower bound holds on highest-weight vectors.

## 3. Transfer to the entire sector core using an existing Lean lemma

This is essential. A vector in the isotypic component need not be a highest-weight vector or even an eigenvector of the chosen generator.

Given $f\in\mathrm{phys}(n)$, `OddLevel.level_iff` supplies a finite-dimensional stable $W_0$ all of whose nonzero stable subspaces meet the exact highest-weight equations of degree $n$. Intersect it with the invariant core, obtaining $W$ as in `OddSpace.space_bound`. Each nonzero stable subspace of $W$ has a nonzero highest-weight vector in the physical core and in `phys(n)`; the latter follows using the subspace itself in `level_iff`. By `phys_le` it is in the common odd core, so step 2 applies.

Now use `MixedTypes.shifted_nonneg`. Set the linear map $e=\mathrm{coreToL2}$, rotation data to the original `rot M`, $H$ to the symmetric core Hamiltonian commuting with those rotations supplied by `HeavySpace.exists_hamiltonian`, $Y=0$, its coefficient to zero, and shift $C-A d^{2/3}$ (the lemma permits any real shift). The hypothesis on every nonzero stable subspace is precisely step 2. Its conclusion is

$$
q(f)\ge (A d^{2/3}-C)\,\|f\|_2^2\quad\text{for all }f\in\mathrm{phys}(n).
$$

This avoids an unproved domain claim, and avoids replacing the angular momentum operators by a scalar on the full sector.

## 4. Transfer to every eigenvalue

`FormSpectrum.eig_ge` is designed for a lower form bound on a core and transfers it to the eigenvalues of the completed form. Apply it to step 3 exactly as in `OddTarget.F_positive`, with $\varepsilon=A d^{2/3}-C$ (no positivity hypothesis in eig_ge). By `OddTarget.mem_F`, nonzero sector eigenvectors correspond to these form eigenvectors. `Sector.K_odd` and S7c then give the claimed spectral lower bound, including the minimum. All constants in (1) and $s$ are common to every odd degree.

## Checks and limitations

- The coefficient $A$ is symbolic. Extracting usable explicit values for the common confinement constants and for $s$ would require more analysis.
- Keeping the positive moment is essential. A large nonzero rotation weight by itself cannot exclude a low-energy state escaping to arbitrarily large radius.
- The elementary minimization was checked by exact rational identities and inequality tests in check_estimates.py. Those tests do not verify the BFSS operator or Lean proof.
- This proves no upper bound or matching exponent for $a_n$. A suggested upper-bound trial family should first demonstrate the correct gauge stabilizer and fermion transformation on a regular matrix orbit.
- No even-sector bound follows because (1) uses `OddSpace.space_bound`.
