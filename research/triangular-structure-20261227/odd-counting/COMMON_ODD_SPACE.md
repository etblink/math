# A consequence of the common odd-space theorem

**A, analytical deduction from tested sources.** 2026-12-27. No new Lean declaration, gate, or priority claim.

Write $K_n$ for the sectors in `FCP.Sector.K`, for odd positive natural $n$. Let $S_*$ be the closed subspace of the full Hilbert space given by `(oddPhysical.map coreToL2).topologicalClosure`. Use the isometric inclusion of the physical Hilbert space in the full Hilbert space throughout.

## Donors and proof

All source paths and blobs below refer to the SEC1 tested revision. See SOURCES.tsv for exact pins.

1. `OddLevel.phys_le` embeds each individual odd core `phys l` into `oddPhysical`. `OddTarget.D` and `OddTarget.S` identify the individual closure. `Sector.K_odd` identifies that closure with $K_n$ on taking the odd integer associated to $n$. Closure is monotone and the physical inclusion is continuous. Thus every $K_n$ embeds into $S_*$. This argument requires no assertion that $S_*$ equals the closed sum of those $K_n$. In particular, `oddPhysical` is defined using odd integer weights.
2. `OddSpectrum.odd_spectrum` gives a single family $E_*(t)$ of complex submodules of the full Hilbert space. Membership is equivalent to `PhysicalSpectrum.IsEigen t u` together with membership in $S_*$. The theorem gives finite dimensions, finiteness of the real set of nonzero eigenspaces under any real energy ceiling, completeness on $S_*$, and one common `ε > 0` for all its nonzero eigenspaces.
3. `SectorStatements.S7c` identifies each odd-sector spectrum with the real energies of nonzero physical eigenvectors in $K_n$. `SectorStatements.S7d` supplies the submodules $E_n(t)$, with membership characterized by the same physical eigenvector predicate and $K_n$. Their isometric images in the full Hilbert space lie in $E_*(t)$ by steps 1 and 2. By `Sector.K_orthogonal` (also S5), the images belonging to distinct $n$ are orthogonal.
4. For every real ceiling $B$, define $F_B = \{t \le B : E_*(t$ \ne 0\}). It is finite. For each $t\in F_B$, any finite sum of the dimensions of the mutually orthogonal $E_n(t)$, taken over odd $n$, is at most `dim E_*(t)`. Therefore the nonnegative integer sum over all odd $n$ exists, is finite, and obeys
   $$
   \sum_{n\text{ odd}} N_n$B$ \le
   \sum_{t\in F_B} \dim_{\mathbb C} E_*(t) < \infty,
   \quad
   N_n$B$=\sum_{t\le B} \dim_{\mathbb C} E_n(t).
   $$
   Here $N_n$ counts multiplicities, including rotation multiplicities. The finite-sum argument avoids any exchange of infinite conditionally convergent series.
5. S7c ensures a nonempty infinite spectrum in every odd sector. Its common positive lower bound and local finiteness imply it has a minimum $a_n$. By step 4, only finitely many odd $n$ satisfy $a_n\le B$, for every $B$. Equivalently $a_n\to+\infty$ along the odd integers. Step 2 also gives $a_n\ge\varepsilon>0$ simultaneously for all odd $n$.

## Scope and failure tests

Finiteness sector by sector alone would not suffice. For example, on the orthogonal Hilbert sum of countably many copies of \(\ell^2(\mathbb N)\), put the positive diagonal operator with eigenvalues $1,2,3,\ldots$ on each copy. Every sector has the S7c/S7d spectral properties, yet energy 1 has infinite total multiplicity. Reusing the common odd-space theorem excludes this example. The common positivity quantifier also matters: positive minima $1/n$ in separate copies need not have positive infimum.

The argument requires the same original Hamiltonian and the same eigenvector predicate at both levels. It also uses orthogonality and the isometric inclusion, so counting a representation label twice would invalidate the estimate. No monotonicity in degree is shown. No numerical bound on the common gap or on the number of states is yet supplied.

## Relation to earlier records

The uniform estimate on `oddPhysical` and common compactness already appear in ODS1. SEC1 supplies the sector identity and orthogonality. This record makes their counting consequence explicit. In the SEC1 qualification record the stated gap for an individual sector is allowed to depend on $n$. The stronger common gap follows using the additional donor above. Preserve both formulations and do not alter the qualification record. Nothing here asserts the full-Hamiltonian gap, absence of continuous spectrum elsewhere, or any conclusion on other highest weights or supersymmetry multiplet labels.
