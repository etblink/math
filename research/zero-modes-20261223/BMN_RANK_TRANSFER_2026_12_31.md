# Transport of the massive rank bound and a finite Bessel test

31 December 2026. Analytical, unreviewed. Baseline 5c6f5ad67d9e0346f061e0a141af0d0637dbe02a. This supplements [the uniqueness review](BMN_UNIQUENESS_REVIEW_2026_12_31.md), §§2–5. No Lean run or new qualification. The input estimates here remain conditional, especially the odd bound and the separated trial.

## 1. A closed-range argument at mass one

Work in the same fixed gauge- and G-invariant Hilbert space for every h>0. Assume D_h is a densely defined self-adjoint odd charge with grading-invariant domain. Put K_h=ker D_h and let P_h be its orthogonal projection. Suppose the odd restriction satisfies ||D_h y|| >= g ||y||, g=sqrt(2). No compactness hypothesis is needed in this argument.

Fix h and write B for D_h from odd inputs to the even space. Its range is closed. Indeed convergence of B y_n forces y_n Cauchy by the bound, and closedness of D_h identifies the limit. The even orthogonal complement of ran B is exactly K_h. For an even vector perpendicular to ran B, the pairing against D_h on even inputs vanishes by parity as well. Self-adjointness therefore puts that vector in the domain with image zero. The converse is symmetry, and the odd bound excludes odd kernel vectors.

For even x in the domain put z=x-P_h x. Choose odd y with B y=z. Then

    ||z||² = |<x,D_h y>| = |<D_h x,y>| <= ||D_h x|| ||z||/g.

Add the odd estimate in squares, using orthogonality of the two outputs. This proves

    g ||(1-P_h)x|| <= ||D_h x||                                          (1)

on the whole selected graph. No vector was assumed in the domain of D_h squared. Symmetry alone would leave an adjoint-domain gap in the range argument.

## 2. Rank propagation using only nearby kernel vectors

Let I=[a,b] be any compact positive interval. On the common smooth invariant core write D_k-D_h=(k-h)V for the bracket multiplier. The [dictionary](BMN_LITERAL_OPERATOR_AND_VACUA_2026_12_31.md), §6, gives under its core hypotheses

    ||V f||² <= C_V sum_{i<j} ||[x_i,x_j] f||²
              <= (4 C_V/a²) ( (3/2)||D_h f||² + C_I ||f||² ).

Take C_I nonnegative. The first inequality follows by finite Cauchy–Schwarz and bounded Clifford matrices. The second uses the original 2/3 comparison, so the improved 4/5 is optional.

For x in K_h take invariant core approximants f_n -> x with D_h f_n -> 0. Apply the inequality to differences to see V f_n converges to some v with ||v||<=L_I ||x||, where L_I=2 sqrt(C_V C_I)/a. Closedness of D_k on this same ambient space gives x in Dom D_k and D_k x=(k-h)v. This proves exactly the cross-domain statement needed on kernels. General graph equality and analytic perturbation theory are dispensable here.

By (1) at k,

    ||x-P_k x|| <= |k-h| L_I ||x||/g.
    ||P_k x||² >= (1-(|k-h| L_I/g)²) ||x||².

For |k-h| L_I < g this makes P_k injective on K_h. To propagate an UPPER bound from h to k use the reverse injection P_h on K_k, available by the same uniform estimate. This direction matters. Start at one small positive coupling with dim K_h<=2 from [two-well localization](BMN_TWO_WELL_INDEX_2026_12_31.md), §5. Join it to any desired positive coupling by a finite mesh in I with each step satisfying the strict inequality. Composing the injections embeds the target kernel into the starting one. No uniform mesh to infinity, no continuity at h=0, and no initial finite-dimensionality of the target are required. Both injections yield equal dimensions if desired. This removes the need for compact resolvent, spectral projections onto moving windows and index theory from this part of the upper bound.

## 3. An explicit three-vector test with no output cross terms to estimate

For a single h let e_1,e_2,w be unit vectors in the fixed Hilbert space, e_1 perpendicular to e_2. Only w must be in Dom D_h. Suppose z_i in Dom D_h approximate e_i. Set

    d_i = ||e_i-z_i|| + ||D_h z_i||/g,
    rho² = |<e_1,w>|² + |<e_2,w>|²,     r = ||D_h w||².

Then dim K_h<=2 implies the necessary inequality

    1 <= d_1² + d_2² + r/g² + 2 rho.                                    (2)

Proof. The projection distances of e_i are at most d_i by contraction of 1-P_h and (1). For w the squared distance is at most r/g². Thus the three squared projected norms sum to at least 3-d_1²-d_2²-r/g². For any unit kernel vector v, write s for the norm of its projection onto span(e_1,e_2). By Cauchy–Schwarz,

    |<v,w>| <= s rho + sqrt(1-s²) sqrt(1-rho²),
    s² + |<v,w>|² <= 1 + rho.

For the latter inequality the excess over 1 is at most
rho [rho(2s²-1) + sqrt(1-rho²) 2s sqrt(1-s²)], bounded by rho by the two-dimensional unit-circle identity. Sum over an orthonormal basis of K_h of size at most two and interchange the finite sums. This proves (2), including the trivial zero-rank case.

For g²=2 the concrete tolerances r<=3/2, d_i<=1/8, rho<=1/16 give at most 29/32 on the right. The contradiction has margin 3/32. These are sufficient tolerances, with no computed coupling threshold. Approximate orthogonality of the states suffices. No orthogonality of their charge outputs, Gram determinant limit, or common support boundary is required.

Negative control. In three dimensions take the projection onto the first two coordinates, use squared energy 2 times the squared third coordinate and let e_1,e_2 be the first two coordinate vectors. A normalized equal mixture of e_1 and the third vector has energy 1. All three individual energies are below 2 and the vectors are independent, yet the span includes a vector of energy 2. This tests the projection inference alone. It shows why an overlap condition or a whole-span estimate is needed.

## 4. Application to the actual massless kernel

Assume two orthonormal physical zero modes phi_i. Take e_i=S_h phi_i, with S_h phi(x)=h^(27/6) phi(h^(1/3)x). These remain exactly orthonormal and gauge and G fixed by the rotation input. They need no massive graph membership. Let chi be one fixed smooth compact radial cutoff equal to one near zero. Put z_i=chi e_i. On smooth fields D_u(h,0)S_h=h^(1/3)S_h D_u(1,0). For each fixed h pass this formula after multiplication by chi to the full closed zero-column graph using smooth approximants. The commutator and the cut-off linear mass multiplier are bounded, hence

    D_u(h,1) z_i = [D_u(h,0),chi] e_i + M_u chi e_i.

Here the right side is an equality in L². If the approximants are only full-space core vectors, first take the full graph limit, then use the reducing gauge/G projection or average the approximants. One cannot simply declare the approximants invariant. No h-uniform approximation of a massless derivative is required. For any fixed radius t>0, ||1_{|x|>=t}e_i|| equals the L² tail of phi_i beyond h^(1/3)t. It vanishes at infinity. The commutator is supported away from zero, while the bounded mass multiplier on the cutoff tends to zero at the origin. Splitting there proves d_i -> 0 without a massless first moment.

The projected trial from §4 of the review supplies normalized w_h with r<=3/2 eventually at one fixed cutoff. To obtain rho -> 0 it suffices that its norm in shrinking balls be uniformly small in the sense lim_{t down to 0} limsup_{h to infinity} ||1_{|x|<t} w_h||=0. Indeed split each overlap at t and use the preceding tail estimate. The reviewed fixed inner support bound is stronger. In particular chi need not be tuned to the separated trial. Taking sufficiently large h in (2) rules out two massless zero modes. This conclusion is an upper bound only. The local FIXED52 lower bound is separate.

## 5. Reuse and limits

I checked the stored V7 catalogue and the following Lean sources at the baseline.

- [ZeroModeInvariance](lean/ZeroModeInvariance.lean) supplies zero_mode_graph and zero_mode_rotation_invariant. The former reaches the full closed column graph, precisely the input to the fixed-h approximation above. The latter still needs the identification of the subgroup G with paired rotations.
- [WeakRotation](lean/WeakRotation.lean) supplies FCP.WeakRotation.radialCutoff, radialCutoff_one, radialCutoff_radius, radialCutoff_gradient_zero and radialCutoff_smooth. Take its parameter equal to 1 throughout. The cutoff is one up to radius 1 and zero outside sqrt(2). Its parameter is independent of the coupling. Compactness of the transition shell bounds the derivative.
- [ClosedMultiplet](../colour-cell-20261223/lean/ClosedMultiplet.lean) has joint_mixed_pairing as a closure-transfer pattern and closed_mixed_pairing for the massless real-spinor norm comparison. Neither supplies the new massive graph estimate.
- [FormSpectrum](../claim-a-20261223/lean/FormSpectrum.lean) contains eig_finite and eig_complete for the previous compact spectral approach. Equations (1)–(2) avoid transporting that whole construction to this charge.

The independent obligations remain the selected massive self-adjoint realization and symmetries, the odd gap, bracket control on its core, the small-h kernel upper bound and one separated trial. Nothing here proves the reflection phase or computes the trial's projected energy. No claim about an isolated massless eigenvalue is used.
