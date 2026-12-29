# General isotypic reduction and escaping spectral witnesses

2026-12-28 Pacific. Mathematics Project Lead. Analytical work at `84488b5bc36aa87cd3de2099f34ec1aa2bbce5e5`. No Lean run or new qualification. Continues [S1 for all words](S1_ALL_WORDS_2026_12_28.md) and the [S1–S2 obligations](STATEMENT_OBLIGATIONS_STAGES_1_2_2026_12_28.md). The covariance, highest weight and nonzero global norm of the mixed trial remain assigned to the Mathematics Assistant. This note does not depend on the outcome of that assignment for its results about the already established even scalar sectors.

## 1. Isotypic projection from a single finite reference module

Let U be a unitary representation of any group on a complex Hilbert space P, H self-adjoint, and every U(g) commute with H on its domain. Let W be a nonzero finite-dimensional invariant irreducible subspace. Use finite formal group combinations c, write T_c=Σ c_g U(g), and put

    I_W = {c : T_c|W=0},    J_W = ⋂_{c∈I_W} ker T_c.

This is the same full-relation construction as RotationSector.FullRelation, with a finite reference representation in place of the scalar polynomial reference. The following proof needs neither Haar integration nor a classification of highest weights to establish the projection.

* Joint space is closed and invariant. For v∈J_W, T_c U(a)v=0 because the right-translated combination c·a belongs to I_W.
* Every equivalent finite-dimensional invariant copy of W lies in J_W, by intertwining. This direction is already given by SectorAlgebra.like_relations for cyclic W.
* Conversely let v∈J_W. Set B=span{U(g)|W}⊂End(W). Define a linear surjection F_v:B→span{U(g)v} by F_v(T_c|W)=T_c v. It is well-defined by the definition of J_W, and it intertwines left multiplication by U(a)|W with U(a). Choose a basis w_1,...,w_d of W. B embeds equivariantly into W^d by the column map b↦(bw_1,...,bw_d). This is injective because a linear map is determined by its values on a basis. In the inherited inner product this is a finite-dimensional unitary module. The kernel of F_v is invariant, and its orthogonal complement in B is invariant since the group acts by unitaries and includes inverses. F_v restricts to an equivariant linear isomorphism from that complement to span{U(g)v}.
* Every finite-dimensional invariant submodule of W^d decomposes into irreducibles by recursively taking an invariant orthogonal complement. For each nonzero irreducible summand, at least one coordinate projection onto W is nonzero. That projection intertwines, and its kernel and image are invariant. Irreducibility on both sides makes it an isomorphism onto W. Thus span{U(g)v} is a sum of copies of W, and v belongs to the algebraic sum (take the identity element).

Consequently J_W is exactly the closed isotypic span of copies of W (in fact each v∈J_W has finite-dimensional cyclic span of dimension at most d²). The latter claim is about the orbit of one vector, not the dimension of the isotypic space. Arbitrarily large multiplicity is allowed. The proof avoids using Burnside's theorem. It also works before identifying the traditional name of the irreducible type.

For the literal physical P₀, PartialWaves.actP_commutes proves commutation for each paired rotation. Reducing.commutes_sum makes T_c commute with H₀; Reducing.commutes_joint gives the orthogonal projection onto J_W commuting with H₀. JointProj_eq_self, jointProj_idem and jointProj_symm give its range, idempotence and symmetry. Apply the existing part and spectrum machinery exactly as RotationSector does. The reference W may be obtained from any one nonzero mixed trial once the assistant proves its finite orbit and irreducibility. For all other trials, membership follows once their orbit modules are of the same type. For a formal equality with the closure of highest-weight **core** modules in S2b, still prove that all those core modules are of type W and that every isotypic vector is approximable by such core modules. The abstract proof above establishes the usual Hilbert-space isotypic definition directly; it does not prove that last core-density comparison alone. A sufficient additional route would be approximation by equivariant projection of a dense invariant core with projection preserving that core, then finite-dimensional highest-weight decomposition. No such preservation lemma is claimed here.

## 2. Two-charge approximation gives an actual Hamiltonian-domain sequence

General Hilbert lemma. Let Q be symmetric and H=Q² self-adjoint and nonnegative on the natural composition domain. Let P be an orthogonal reducing projection for H. Suppose for a fixed E≥0 there are unit vectors u_n∈ran P∩Dom Q tending weakly to zero, and g_n∈Dom Q, with

    ||Q u_n−g_n|| ≤ ε_n,
    ||Q g_n−E u_n|| ≤ ε_n,   ε_n→0.

The auxiliary vector need not lie in ran P. Let R=(H+1)⁻¹. This inverse is everywhere defined and bounded by 1 because H is nonnegative self-adjoint. For y arbitrary, a=Ry belongs to Dom H, Q a belongs to Dom Q, and

    ||y||²−4||Q a||² = ||(H−1)a||² ≥0.

Indeed y=Ha+a, and Re⟨Ha,a⟩=||Qa||² by symmetry. Thus ||QR||≤1/2. The resolvent argument uses only the negative-energy inverse and the square identities, without needing sign(Q) or H^(−1/2).

For a single pair (u,g), test against arbitrary y and expand using symmetry of Q and R:

    ⟨u−(E+1)R u,y⟩
       = ⟨Q u−g, Q R y⟩ + ⟨Q g−E u,R y⟩.

Here E is real; this formula holds with either convention for the complex inner product. It follows that ||u−(E+1)R u||≤3ε/2. Define v_n=(E+1)R u_n. Since P commutes with H on its domain and is idempotent, solving (H+1)a=u_n gives Pa=a by injectivity. Thus v_n lies in Dom H∩ran P. It tends weakly to zero, its norm tends to one, and

    (H−E)v_n=(E+1)(u_n−v_n).

In particular ||(H−E)v_n||≤(3/2)(E+1)ε_n. Normalize by ||v_n|| for large n. This is a singular Weyl sequence on the reducing sector. No second derivative estimate of u_n is needed. v_n need not retain the support of u_n, but is within vanishing norm distance of it.

A standard paper consequence is that E belongs to the essential spectrum defined by the singular Weyl criterion (or spectrum modulo isolated eigenvalues of finite multiplicity). For any fixed open energy interval containing E, the spectral projection of the sector onto that interval has infinite-dimensional range. Direct proof: if the complement is at distance a>0 from E, the squared residual of v_n bounds a² times the squared norm of its complementary projection. A finite-rank projection would send the weakly null sequence to zero in norm, a contradiction. This does not exclude embedded point spectrum, nor establish absolutely continuous spectrum.

## 3. Apply already-qualified EPW1 and SEC1 donors

This is an analytical consequence of existing source theorems, without relying on the new first-order cancellation.

Read PartialWaves.trial_exists and its proof. It accepts arbitrary lower radius L₀ and η>0, calls FarTrial.far at τ=√(2E), and sets u=wave m · f with f supported on L/2≤r≤4L, L≥L₀. The proof of PartialWaves.not_regular_of_trial supplies both charge-domain witnesses and obtains two residual bounds ≤δ||u|| using

    η=min(1, δ/(18·576^m)),
    L≥72 m·576^m(E+1)/δ.

Enlarge the lower radius to the maximum of that threshold and 2n. This does not affect the inequalities in the proof. PartialWaves.Trial.low and pos give u≠0. Choose δ=1/n and normalize u and g together. The supported u_n vanish on r<n. For every fixed L² vector h, |⟨u_n,h⟩|≤||1_{r≥n} h||→0 by integrability. This explains why cofinal support, which the current abstract Trial record does not explicitly retain, is needed as part of the witness statement. It is explicit in FarTrial.far and the multiplier construction; add it at the witness source rather than infer it from Trial alone.

RotationSector.W_le and Sector.K_even give u_n∈K_{2m}. The projection in RotationSector is reducing and the native common square binds Q₀²=H₀. Apply section 2 including m=0 and E=0. Every E≥0 on every even scalar rotation sector has a singular sequence obtained from the actual escaping EPW1 trials. Since H≥0 the essential spectrum equals [0,∞). The set equality alone already follows abstractly from SEC1 (every point of a half-line is non-isolated); the additional content here is the escaping charge witness and the explicit domain repair, not another proof that the even sector spectral set is the half-line.

For the mixed sector, once S2a–b hold, S1c gives the first residual with g=τN₀u, and the second from the prefixed words using N₀²=1/2 and τ²/2=E. For any δ choose L large with C L^(2m−1)||f|| ≤ δ c_m L^(2m)||f||, taking the maximum of the constants for both residuals (including τ). If τ=0 set g=0. Choose cofinal shells as above. Then sections 1 and 2 apply. This is conditional on the remaining mixed trial and reference proof, not a new mixed-sector theorem.

## 4. Exact source map and limits

Pinned source files opened:

- research/partial-waves-20261226/lean/{Reducing,PartialWaves,FarTrial,Rotated}.lean.
- research/rotation-sectors-20261226/lean/{Sector,SectorAlgebra,TopSpan,OrbitSpan,RotationSector,SectorStatements}.lean.
- research/invariant-spectrum-20261225/lean/PointwiseHamiltonian.lean.
- The S1/S2 obligations, S1 all-words checkpoint and formalization plan in this directory.

For a formal consumer, first generalize the existing relation record to a finite reference orbit (or simply a reference submodule), reuse commutes_joint, and extract the cofinal two-charge witnesses as a standalone lemma from not_regular_of_trial with the source support condition. The domain-repair estimate uses only the qualified negative-energy regularity and square_points. It gives a quantitative way to use the weak residual even if the functional calculus for multiplet labels is delayed.

No claim about original zero-energy eigenvectors, continuous spectral type, or label 0. No CI or new gate. This is an analytical research checkpoint with existing qualified donors; the general reference-module argument, domain repair, and escaping witness statement have not been independently read or Lean-verified.
