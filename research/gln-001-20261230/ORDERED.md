# GLN-001 V — Ordered corrections for the ten pure-S sections

December 30, 2026 Pacific. A+C. Source baseline e1fadc3892cc93bf84995b663ea5e74ed3b61565. This is a reconstructed and rerun version of the previously reported but unpersisted checkpoint. The previous scratch files did not survive the workspace restart. The implementation was recovered from the earlier conversation's code and rerun. No claim of byte identity with the lost original artifact.

## Attribution correction

The [archived analytical audit](../computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md) already describes the spatial/colour inverse system and the aggregation over six spare axes. Credit for that reduction belongs to the earlier FIXED52 work. [IV](ORBIT_TAU.md) and V provide a separate implementation using the recent triangle graph and a consistency check of the reconstruction. Any suggestion in IV that the orbit reduction itself is new or that GLN originated it should be withdrawn. We have no comparative Lean cost measurement.

## Forms and reconstruction

Use the literal axes, normalized seed and 27 coordinate conventions in IV. Let G=X^T X and s,u,v be its elementary invariants. For e=(i,a), put

    B_e = sum_(h,b) X_hb D(F-F^T), F = gamma_h gamma_i tensor E_ba,

where D(M)=theta^T M theta, E_ba is a matrix unit and {theta_i,theta_j}=delta_ij. See the [Ward reduction](../zero-modes-20261223/FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md), [native A operators](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeAOps.lean) and [assembly](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeAAssembly.lean). In the frozen normalization, using real inner products,

    nu_ab = sym_ab sum_i X_ia <P, partial_ib Q>
    t_ab  = sym_ab sum_i X_ia <P, B_ib Q>/2
    beta  = sum_e <P, B_e partial_e Q>/2.

The skew operator is moved to the left, changing sign. This permits projecting its output onto the mask support of the other operand only inside the pairing. A right invariant factor g times Q contributes the extra term sum_j (partial_j g) t_jj(P,Q)/x_j to beta on the regular slice. For homogeneous pure powers trace nu is q times mass, trace t vanishes, and for q=1 beta = -8 mass. These controls are applied before physical row assembly.

Proper rotations transport gamma, colour matrix units and the invariant seed. The skew part and the chain rule transport B and derivatives; hence beta is invariant, while the two symmetrized matrices are equivariant under colour conjugation. Simultaneous active-row and colour sign changes of two axes fix a diagonal and force off-diagonal entries to vanish. Independent proper row sign flips imply evenness in each diagonal coordinate, so odd total degree is zero. Permutations transport distinguished diagonal entries. For the distinguished variable z_j=x_j^2, symmetry in the other two variables reduces a polynomial entry to a polynomial in s,u,v,z_j. The other pair has sum s-z_j and product u-s z_j+z_j^2. Reduce z_j^3=s z_j^2-u z_j+v to obtain form I,G,G^2. The explicit x_j factor and evenness make each entry divisible by z_j, so its I coefficient is divisible by v (specialize z_j=0). At each distinct nonzero diagonal use the exact three-point Vandermonde inverse, then reconstruct the three coefficients in the weighted homogeneous basis. Beta is scalar. Exact elimination checks full rank through weighted degree seven. The two excluded diagonals test every reconstructed coefficient. Extension to all configurations follows by polynomiality and proper diagonalization, including repeated and zero singular values.

## Results

| Family | Ordered records | Nonzero records | Nonzero coefficients |
| --- | ---: | ---: | ---: |
| nu | 100 | 52 | 268 |
| beta | 100 | 52 | 180 |
| t | 100 | 38 | 260 |

All 300 records agree coefficientwise with the pinned reconstruction. Each family contains detected transposes; t is antisymmetric in section order. The implementation shares the decoder, graph and orbit routines of IV, so this is independent evaluation with shared source binding, not a separate native qualification. The odd-degree zeros are inferred analytically. The six mixed sections and v (CV insertion) remain outside this pass. The O5 premises and zero-mode existence remain native-open.

## Reproduction

Python 3.10+, NumPy 2+, assertions enabled, from the repository root:

    d=research/gln-001-20261230
    export PYTHONPATH=research/zero-modes-20261223/triangle-moments-20261230
    python "$d/ordered.py" > /tmp/ordered.json
    cmp /tmp/ordered.json "$d/ordered.json"

Optional accelerated route, independently cross-checked against full NumPy on the first fixture during the accelerated run:

    tmp=$(mktemp -d)
    cp "$d/ordered.py" "$d/orbit_tau.py" "$d/directional.cpp" "$tmp/"
    g++ -O3 -shared -fPIC "$tmp/directional.cpp" -o "$tmp/directional.so"
    python "$tmp/ordered.py" --fast > "$tmp/ordered.json"
    cmp "$tmp/ordered.json" "$d/ordered.json"

The weighted term bound before scatter is twice the count weighted by |x| times the largest absolute input component, below 2^62. Individual flip maps are injective, term coefficients at most two, mask indices within 24 bits. All normalization and interpolation use Fraction. The successful accelerated run gives eleven distinct fixtures, nine fit and two holdout, with full first-fixture backend equality. All four literal input Git blob hashes are checked by the donor. No Lean run, gate, CI or modification of the existing source trial.
b53c9882711ac8fcb1dd3557e6141dc5444a116fb008c52442dce69a5ca42b50  scratch/ordered.json
2f5ded96bf171faeb65ab8ac3ac1678ac186148a1a509f99ec86bbf4b0344857  scratch/ordered.py
98e01d6145bc4a9b18966fb7a47a219cd6d02a730becb9f5bae60cdd2542c7ec  scratch/directional.cpp
