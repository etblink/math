# First-order cancellation and exact mixed-type anchor norm

2026-12-28 Pacific. Mathematics Project Lead continuation of [S1–S2](STATEMENT_OBLIGATIONS_STAGES_1_2_2026_12_28.md). Source baseline: `3f38bada6461bd130a4be5e96fc2744d693b5a61`. **A (new analytical derivations) + C (finite exact arithmetic check).** Not independently reread, not compiled in Lean, no qualification or new spectral theorem. The original paired relative SU(2) carrier and original charges are intended throughout; the remaining formal source bindings are explicit below.

## 1. A coordinate-free annihilator for every rank-one point

Write x as a real 9×3 matrix, r=‖x‖, u=x/r, p=n⊗q with n and q unit. Write Γ=γ(n), θ^a_s=Σ_C a_C θ^C_s for a real colour vector a. Source CAR are {θ^a_s,θ^b_t}=⟨a,b⟩δ_st Id with self-adjoint θ; real gamma matrices are symmetric and satisfy {γ(v),γ(w)}=2⟨v,w⟩ Id. In particular Γ²=Id. Let (q,b,c) be a positively oriented orthonormal colour frame; put η_s=Σ_t Γ_st θ^c_t and D_s=iθ^b_s−η_s.

The literal field expansion (FieldPowers.field_eq, paired_structureConstant) gives Y(p)=√2 i Σ_s θ^b_s η_s, with all signs fixed by ε(q,b,c)=+1. Thus

    Σ_s D_s†D_s = 16 Id + √2 Y(p).

AnchorLevels.rank_one_point gives ‖Zp(p)‖=z₀>0 and Y(p)Zp(p)=−(16/√2) Zp(p) (expand the polynomial (X−C e₀)P and use e₀). The sum of the nonnegative squared norms ‖D_s Zp(p)‖² is zero, so each D_s kills Zp(p). This avoids eigenbasis construction or transporting individual annihilation operators.

Define K(v)_β=Σ_{i,A,s} v_iA γ^i_{βs} θ^A_s; Nβ(x)=K(u)_β. Symmetry of γ and symmetry of each column's spatial outer product show {Nα,Nβ}=δ_αβ Id by CAR. Each Nβ is self-adjoint and squares to Id/2. At p, Nβ(p)=(Γθ^q)_β anticommutes with every D_s. Hence D_s W(p)Zp(p)=0 for every finite word W (including empty), regardless of order.

## 2. S1a: polynomial first-order cancellation

In the original charge the derivative term is −iK(∂)_β and the multiplication term is potβ=(1/√2)Pβ, where Pβ(x)=Σ_{i,j,A,B,C,s} ε_ABC (γ^{ij})_βs θ^A_s x_iB x_jC, γ^{ij}=(γ^iγ^j−γ^jγ^i)/2. Here V=PotentialCalc.V=½[(tr xᵀx)²−tr((xᵀx)²)]. Consequently ∇V=2x(r² I−xᵀx). At p, V=0, ∇V=0, and

    d(∇V)_p[y]=2(I−nnᵀ)y(I−qqᵀ).

Use the polynomial extension Tβ(u)=iK(∇V(u)−u V(u))_β+Pβ(u). On the unit sphere it equals √2 Bβ(u), for Bβ=iK(∇G)_β+potβ, G=V/(√2 r). The −uV term has zero derivative at p. P(p)=0. Tangent displacements δn⊗q+n⊗δq, including radial, have dP_p=0. For a normal y=m⊗b, m⊥n, the two cross terms in P give 2γ(n)γ(m)θ^c, while the gradient term is 2iγ(m)θ^b. Hence

    dT_p[m⊗b] = 2γ(m)(iθ^b−Γθ^c).

The analogous formula for directions m⊗c uses the positively oriented frame (q,c,−b). By section 1 the entire derivative kills W(p)Zp(p).

Let F(u)=Tβ(u) W(u)Zp(u), defining W via polynomial K(u) on the ambient space. FieldPowers.Z is a polynomial; no normalized factors remain. F(p)=0 and dF_p=0 since Tβ(p)=0. Expand each monomial at p by the binomial formula: constant and linear sums vanish, remaining monomials contain at least two displacement coordinates. Since |p_iA|≤1 and ‖u−p‖≤2, the sum of the coefficient norms times fixed degree-dependent factors gives a uniform C with ‖F(u)‖≤C‖u−p‖². RankOne.rank_one supplies some p with ‖u−p‖²≤36 V(x)/r⁴. B has degree 2, while W and Z=Zp(u) have degree zero. Therefore

    ‖Bβ(x) W(x) Z(x)‖ ≤ C' V(x)/r²,    r>0.

All constants may depend on the word and charge index; no choice of a differentiable nearest p, no compactness argument about minimizers, and no full Fock matrix construction is required. Replacing the minus sign in D with a plus sign would instead give Σ D†D=16 Id−√2Y and squared-norm sum 32 z₀², not zero.

## 3. Good-shell consequences and exact source obligations

For a fixed finite homogeneous degree-k polynomial/word multiplier A=Σ_a p_a W_a, take the original Ψ=exp(iτr)χ(r/L)exp(−G) Z. On L/2≤r≤4L, derivative of the radial phase gives exactly τNβ, not −τNβ. Derivatives of χ(r/L) are O(1/L); derivatives of normalized word/seed polynomials are O(1/r), and derivatives of p_a are O(r^{k−1}). The product rule and section 2 bound the remaining residual pointwise by C L^{k−1}(1+G)exp(−G). This holds for each additional fixed word on the left, with the finite union of word supports. All functions extend smoothly by zero at r=0. The gauge covariance of N follows from that of the literal theta contracted with x (equivalently the multiplication part of the commutator of the covariant charge with the invariant multiplier r²/2); its source formal binding is still required.

For arbitrarily large good j use L=2^(j+3) and M_j=Exponent.mass G (j+3)>0. Exponent.upper bounds squared residuals by C₁ L^(2k−2) M_j, and squared norms of A Ψ by C₂ L^(2k) M_j. These use (1+G)²≤(1+G)^4 and the cutoff support [L/2,4L], with zero value at the outer endpoint. For the seed on the middle shell, the same polynomial Lipschitz bound gives ‖Zp(u)‖²≥z₀²/2−36 C² V/r⁴≥z₀²/2−36√2 C² G/L³; use Exponent.lower with χ=1. Thus for large good j, ‖Ψ‖²≥(z₀²/4)M_j. Estimate.lower applied at radius L/2 and transported by EvenReference.exact_turn gives ‖h_m Ψ‖²≥c_m L^(4m)‖Ψ‖² with c_m>0. Consequently the simultaneous S1b residual-to-norm bound is O(1/L) for each fixed finite word collection, and S1c's absolute residual estimate ‖Qβ(Af)−τNβAf‖≤C L^(k−1)‖f‖ follows from the same lower bound on ‖f‖ when the products are physical core functions. These are paper consequences, not new Lean declarations. Check literal core/gauge covariance, norm conversion and charge closure bindings against the proposed statements when formalizing. No assertion for bare N or Z at the origin.

## 4. S2a: exact anchor norm without constructing a 2^24-vector

The existing core trial Ψ is rotation invariant; EvenReference.rot_fixed applied to Ψ with τ=0,L=1 gives zero infinitesimal rotation on the smooth core. At a rank-one p, a generator for a transverse plane (v,w)⊂n⊥ has zero orbital derivative coefficient at p. The source fermion generator then gives

    Σ_{a=q,b,c} C_a(A) Zp(p)=0,    C_a(A)=Σ_st A_st θ^a_s θ^a_t,
    A=γ(v)γ(w), for v,w orthonormal.

Here the generator's common scalar is nonzero and irrelevant; the sum is invariant under the orthogonal change of colour coordinates. In Lean bind the source rotation-generator formula and point evaluation before using this identity. Let Z=Zp(p). By section 1, θ^c_s Z=i Σ_t Γ_st θ^b_t Z. Reorder the two factors by CAR to get C_c(A) Z=−C_b(Γ A Γ) Z. For the transverse bivectors A this is −C_b(A)Z since A commutes with Γ. Thus C_q(A)Z=0.

Pick an orthonormal transverse basis e_i (i=0,…,7). Put A_ij=γ(e_i)γ(e_j), T_ij=Γ A_ij for i≠j, and C=C_q. For real skew matrices A,B, CAR directly gives C(A)†=−C(A), [C(A),θ_t]=2Σ_s A_st θ_s and [C(A),C(B)]=2C([A,B]). At p, using N=Γθ^q gives Σ_st(T_ij)_st N_sN_t=C(T_ij). Set v_ij=C(T_ij)Z for i<j, extend antisymmetrically.

Clifford multiplication gives [A_ij,T_jk]=2T_ik, [A_ij,T_ik]=−2T_jk for distinct indices and zero for disjoint pairs. Therefore C(A_ij)v_jk=4v_ik and C(A_ij)v_ik=−4v_jk. Skew-adjointness equates their squared norms. Connectivity of the pairs under replacement of one index gives the same squared norm for all 28. Distinct pairs give orthogonal vectors: choose an index k of the second pair absent from the first and a spare a outside both. Then C(A_ka) kills the first and maps v_al to ±4v_kl for the other index l, so the inner product is zero.

To determine the common norm without any state-vector computation, let P_+=(Id+Γ)/2. The ± eigenspaces of Γ have equal dimension 8 because any transverse γ is an isomorphism between them. The 28 matrices P_+ A_ij restrict to a basis of skew endomorphisms on the plus eigenspace, with Hilbert–Schmidt Gram matrix 8 Id: trace of each nontrivial Clifford word in distinct basis directions of degree <9 is zero (conjugate by one factor for even degree or by a missing gamma for odd degree). In a real orthonormal basis of the plus eigenspace the elementary skew matrices E_ab−E_ba have squared norm 2. The change-of-coordinates matrix D therefore satisfies DᵀD=4 Id. The transformed θ^q still satisfy CAR; C(E_ab−E_ba)=2θ_aθ_b, which has squared action norm ‖Z‖² because θ_a²=θ_b²=Id/2. Hence

    Σ_{i<j} ‖C(P_+ A_ij)Z‖² = 112 ‖Z‖²
    C(P_+ A_ij)Z = ½ v_ij
    Σ_{i<j} ‖v_ij‖² = 448 ‖Z‖²
    ⟨v_ij,v_kl⟩ = 16 z₀² δ_(ij),(kl)  (ordered pairs i<j, k<l).

This holds at every normalized rank-one point, including the source axis-8 anchor; the exact script checks the finite gamma frame calculation at that anchor. It does not compute any full Fock vector and does not independently prove the CAR argument on that carrier.

## 5. Apply the norm to the proposed trial and propagate it to good shells

For m≥1 let z=e8+i e7, w=e6+i e5, X=xxᵀ, A_m=Σ_j (zXz)^(m−1)(zX)_j C_N(Alt(γ^jγ^zγ^w)), where Alt is the signed permutation average over the three gamma arguments (not an unnormalized sum), C_N(M)=Σ_st M_st N_sN_t. At p, zXz=(z·n)² and (zX)_j=(z·n)n_j. Alternation removes the n components of z,w, leaving transverse projections z',w'. In a real transverse basis,

    A_m(p)Z=(z·n)^(2m−1) Σ_{i<j}(z'_i w'_j−z'_j w'_i)v_ij.
    ‖A_m(p)Z‖²=16 z₀² |z·n|^(4m−2) ‖z'∧w'‖²
              =16 z₀² |z·n|^(4m−2) (4−2(|z·n|²+|w·n|²)).

The wedge norm is the Hermitian one; the polynomial contractions use complex bilinear dot products. The last equality follows by the two disjoint coordinate pairs, so Hermitian ⟨z,w⟩=0; |z·n|²+|w·n|²≤1. In particular at n=e8 the norm is exactly 32 z₀² for every m≥1 (i v_76−v_75, with antisymmetry of indexed v). This is an analytical exact value with the stated normalization; if Alt is defined as an unnormalized sum, multiply by 36.

For the global lower bound, choose nine proper signed coordinate rotations taking e8 to each coordinate direction, with rotated z_s,w_s and A_{m,s}. For every p one coordinate has |n_s|≥1/3; hence Σ_s‖A_{m,s}(p)Z‖²≥a_m=32 z₀² 9^(−(2m−1)). On the sphere the nine vector-valued expressions A_{m,s}(u)Zp(u) are polynomials. For their direct-sum vector F, monomial differences give a uniform Lipschitz C. Thus ‖F(u)‖²≥a_m/2−36 C² V/r⁴ by RankOne. On the middle shell χ=1,r≥L, homogeneity of A_{m,s} gives a lower bound for the squared norm of the rescaled aggregate L^(−2m)(A_{m,s}Ψ)_s of exp(−2G)(a_m/2−36√2 C²G/L³). This uses ‖F(u)‖²≥0 before multiplying by (r/L)^(4m)≥1. Exponent.lower gives Σ_s‖A_{m,s}Ψ‖²≥L^(4m)(a_m/2−36√2 C² N₀R₀/L³)M_j. By the original-plane covariance of N and gamma triple contraction, all nine norms should equal ‖A_mΨ‖; this exact finite rotation identity must still be bound to the source action with its inverse convention. If established, the aggregate estimate becomes the required single-vector lower bound, and section 3 applies to it. S2a is advanced, not closed. No highest-weight (S2b), reducing-sector, or weak spectral conclusion (S2c) is asserted here.

## 6. Replay and next mathematics

From a repository checkout (Python with NumPy, tested 2.3.5):

    git cat-file blob b9b8192055c70f0d001d7982669b9823c55562ed > /tmp/anchor-gamma.lean
    python3 research/multiplets-20261227/checks/anchor_chiral_basis.py /tmp/anchor-gamma.lean

The script hashes the input as a Git blob before parsing literal perm/sign arrays. It tests 81 Clifford identities, two 28×28 chiral Gram matrices and two coefficient-frame matrices (1568 entries per family), 672 shared-index and 1680 disjoint commutator identities, plus missing-projection and reversed-sign controls. All passed using exact signed integer arithmetic. The derived norm ratios in the JSON are the analytical predictions above, not numerically evaluated Fock norms. See [script](checks/anchor_chiral_basis.py) and [output](checks/anchor_chiral_basis_2026_12_28.json).

Key named source donors at the pinned baseline: Core.lean (charge, CAR, gamma), FrozenSource.lean (paired_structureConstant), invariant-spectrum-20261225/lean/{FieldPowers,AnchorLevels,PotentialCalc,RankOne,Exponent,Invariance}.lean, partial-waves-20261226/lean/Estimate.lean and the PlaneCovariance donor, rotation-sectors-20261226/lean/EvenReference.lean and the rotation generator formula; see the S1–S2 obligations and formalization plan for the exact original-operator context. Not every donor has been independently requalified. Reuse these identities; do not repeat the prior floating point check or generate a full Fock vector merely to demonstrate nonvanishing.

Next: bind the exact finite rotation action on A_m and test the two highest-weight coordinates against actual rot conventions; state the source-neutral CAR and polynomial lemmas in Lean before concrete bindings. Compare the derivation with the reviewed even-label proof, in particular the sign and normalization of Alt. Lean/lake and compiled donors were unavailable in this session. No new gate, qualification, administrative protocol or upstream contribution. Stage 3 (label 0 and multiplet machinery) and native zero-mode existence remain open.
