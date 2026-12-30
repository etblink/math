# GLN-001 IV — Positive derivative Grams by orbit reconstruction

**2026-12-30 Pacific. A+C.** Independent Project Lead investigation, based on mathematics main `e1fadc3892cc93bf84995b663ea5e74ed3b61565`, GLN pin `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`, following [III](SMOOTH_KERNEL.md). This is a new BFSS calculation, not an imported GLN theorem. The main branch, Assistant's assignment, qualified records, and existing trial remain unchanged.

## Result and scope

Every one of the 55 unordered pure-S section-pair kinetic (`tau`) polynomials in the literal 52-row trial is reconstructed by exact integer/Fraction calculations and a covariance argument. All 76 nonzero rational coefficients match the archived scalar reconstructions. The earlier [diagonal moments](../zero-modes-20261223/FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md) covered 55 mass and 55 Yukawa records on these same ten sections. This extends the A+C comparison to their kinetic records. It overlaps existing low-degree L proofs, so the total count is not the number of new source obligations. No new Lean proof, no O5 closure, no change in any qualification.

The motivating observation from [Gaussian Foundations' faithful codes](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Theta/FaithfulCodes.lean) and [its Weil positivity interface](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Orbits/Main.lean) is to specify a separating family of observables and use positive Gram structure only after binding those tests to the literal object. Our analogue is reconstruction of the *differential* of an equivariant field from its restriction to a generic diagonal slice and its infinitesimal symmetry action. We retain the exact same signed Yukawa term in the energy; the kinetic Gram is positive, not a replacement for the negative Yukawa contribution. The pointwise-kernel route remains excluded for the weighted criterion by [III](SMOOTH_KERNEL.md).

## 1. Reconstruction on the regular slice (A)

Put X in the diagonal form with active row axes (8,7,0), column axes (0,1,2), and positive, distinct a,b,c. Let P be a polynomial field valued in the literal fermionic carrier, equivariant under the proper spatial and colour rotations. In particular P=Y^p w for the fixed invariant seed w. For the skew bilinear D(M)=theta^T M theta, normalized {theta_i,theta_j}=delta_ij, use the conventions of the [Casimir/Ward reductions](../zero-modes-20261223/FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md) and [native local generator identities](../zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md):

    L_ij^sp P = -D(G_i G_j tensor I) P / 4
    L_ab^col P = -D(I tensor (e_ab-e_ba)) P / 2.

Here L_ij^sp = sum_h (x_ih partial_jh - x_jh partial_ih), and L_ab^col = sum_h (x_ha partial_hb - x_hb partial_ha), with ordered pairs. The equations for Y^p w follow from the infinitesimal commutator on Y and annihilation of w, by the Leibniz rule on Y powers. They hold for invariant polynomial scalar multiples as well. Other fields require their own equivariance binding.

There are three radial derivatives, three groups of six spare-row derivatives, and three pairs of active-row off-diagonal derivatives: 3+18+6=27. For the active row i with diagonal entry a, colour a_index, and spare row j,

    partial_(j,a_index) P = L_ij^sp P / a.

Each of the six spare directions has identical contribution to the derivative Gram bilinear, by the SO(6) stabilizer acting on the spatial complement, preserving the fermionic inner product. Compute one representative and multiply by six; no omission of other derivatives.

For two active rows i,j with entries a,b in colours A,B, write U=partial_(j,A) P, V=partial_(i,B) P. At the diagonal point,

    L_ij^sp P = a U - b V
    L_AB^col P = a V - b U

so

    U = (a L_ij^sp P + b L_AB^col P)/(a^2-b^2)
    V = (b L_ij^sp P + a L_AB^col P)/(a^2-b^2).

This exact invertible orbit-tangent system replaces off-diagonal Yukawa propagation by one application each of sparse symmetry generators to the diagonal power vectors. All denominators are nonzero at the chosen fixtures. There is no assertion of uniform conditioning near repeated singular values.

For any two such fields P,Q, reconstruct

    tau(P,Q)=sum_e Re <partial_e P, partial_e Q>

by summing the three radial pairings, the three sixfold representative pairings, and the six active-row pairings. This is a real Gram of the literal derivative vectors, hence PSD for every finite family. Equivalently each pair of orbit tangents contributes the positive matrix inverse pullback of the Euclidean norm on the two true coordinate derivatives, not the unweighted generator Gram. Dropping the colour term or reversing its sign is not legitimate.

The scalar tau is invariant under the proper rotations because the coordinate rotation is orthogonal and the carrier action is unitary. For homogeneous P,Q of degrees m,n it has degree m+n-2. For odd m+n it vanishes by X -> -X on the span of its three columns, with determinant correction on the complement. Otherwise its restriction is a symmetric polynomial in squared singular values and therefore a polynomial in (s,u,v), with weighted degree (m+n-2)/2, weights (1,2,3). Exact full-rank interpolation on distinct nonzero diagonals determines it globally by the invariant-polynomial argument and proper diagonalization. For collisions or zeros we use polynomial equality/continuity, **not** evaluate the singular tangent fractions.

## 2. Exact evaluation of the pure-S trial (C)

The script imports the previously pinned literal decoder and eight-triangle raw graph engine `moments.py`; that module's SHA256 is `2b3e409a3f448d253c83473dd2fe233f8121e746289e4fff3c20e07ad53a6597`. The four input byte hashes are checked as Git blobs by the donor. The 132,002 active masks of the 226 seed sectors support all diagonal K powers (K=sqrt(2)Y). The radial derivative recursion is

    d_j(K^p w)=K_j K^(p-1)w + K d_j(K^(p-1)w).

For the relevant powers p=1,2,3,4,6, calculate the diagonal power and its three radial derivatives from the same graph. The generator matrices above are made from the literal gamma rows; for each real skew M, D(M)=sum_{i<j} M_ij gammaMajorana_i gammaMajorana_j, where gammaMajorana=sqrt(2)*theta. Individual bit flips, parity phases and signs use exact int64 sparse destinations. The spatial/colour first-power tangent relations are tested against separately computed literal off-diagonal K_e w, all 9 independent representative generator relations; reversing a nonzero spatial sign is rejected. Higher-power tangent recovery follows analytically from the generator equations. The sixfold stabilizer counting is analytical, not a numerical assertion. No simultaneous generator action off a generic diagonal is assumed.

Every multiplication/addition in the generator, tangent and graph vector computations is bounded before int64 accumulation, and real Gram dot products use bounded radix-2^20 limbs when the direct int64 sum bound would overflow. Limb products are combined as unbounded Python integers. The normalization for a same-parity pair p,q is division by 2^((p+q)/2)*8072064. All reconstructed scalar values, including products of large physical row coefficients, are exact Fractions. For Gram polynomial multipliers f,g, use the radial product rule; their off-diagonal derivatives vanish at a diagonal because they are invariants.

Fit points: (1,2,3), (1,2,4), (1,3,4), (2,3,4), (1,2,5), (1,3,5). Excluded holdouts: (2,4,5), (1,3,6). The exact linear solve verifies full column rank for each weighted degree through five. The archive is loaded only after deriving every polynomial. The 80 tangent-Gram principal minors checked are all nonnegative, 10 per fixture (the parity blocks of sizes two and three). This is a redundant numerical-exact control; PSD also follows from the reconstruction theorem itself. It is not an independent verification of equivariance. The frozen records are checked coefficient by coefficient against the reconstructed exact polynomials, not just sampled.

The first replay before adding explicit extra overflow guards and core polynomial output also passed all 55 records and 76 coefficients. The final script with these guards includes the nine normalized core Gram polynomials, the full per-fixture section-value dictionary and the frozen-record comparisons.

## 3. Reuse and limits

- This reduces the derivative-source problem to diagonal vector evaluation, three radial recursions and nine symmetry-generator actions (six orbit systems). It avoids the 27 off-diagonal Yukawa derivative recursions. It does **not** prove a Lean cost advantage; the diagonal generator outputs can extend beyond the packed seed-sector union, and the same decoder is shared with the prior moment work. A separate literal-carrier binding is needed.
- If Phi and H3 have verified equivariance and can be evaluated efficiently on the diagonal, the same geometrical reduction applies to their derivatives, without an assumption that they have the same 226-sector support. They have not been evaluated here. The other tau pairs, beta, nu, t, v, and integration/binding remain open except for independently existing results.
- The next independent investigation is to derive the directional Gram family nu and Ward-based beta from the recovered derivative information, distinguishing the value identity from actual native proof cost. Rank and equivariance checks remain prerequisites; no new massive contraction or Assistant task is authorized here.
- Reproduction from the repository root (Python 3.10+, NumPy >=2.0, assertions enabled):

      PYTHONPATH=research/zero-modes-20261223/triangle-moments-20261230 python research/gln-001-20261230/orbit_tau.py > /tmp/orbit_tau.json
      cmp /tmp/orbit_tau.json research/gln-001-20261230/orbit_tau.json

  For the exact evidence baseline use the pinned main source files. No downloaded artifacts required. No external GLN proof dependency, no new qualified result, and no inference to a BFSS zero mode.

Final receipt: 31 nonzero and 24 parity-zero section-pair records, 76 nonzero coefficients, all matched. The three already derived core identities reproduce exactly: tau(Yw,Yw)=720, tau(Yw,Y^3w)=(159680/3)s, tau(Y^2w,Y^2w)=(204160/3)s. A new higher-degree prediction is tau(Y^3w,Y^3w)=(257620736/33)s^2+(70145744/11)u. The other five higher-degree core polynomials are in the receipt.

SHA256:
- orbit_tau.py: 63895c54fc6eaf50ef4714909222025cb0b3b78728e9d4c67b1475270bcb55cc
- orbit_tau.json: 784c93fb9c5110d1cd59d0a306699941ca7834d6c1ea4eb71a003bc7045be802
