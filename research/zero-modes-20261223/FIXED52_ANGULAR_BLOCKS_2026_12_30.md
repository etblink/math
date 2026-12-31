# FIXED52 angular derivatives on four blocks and a 50-pair sufficient set

2026-12-30 Pacific. Mathematics Project Lead. Baseline `311e2f5ecc1676b0a037dcc2af6559e3a76a19eb`.

**A+C**. The paper reductions and two exact computational routes below cover τ and β. No Lean run, new native premise, qualification or existence result here. The Assistant's ν/t/v assignment is unchanged. Continue to target the original 52-row trial. References are [consumer dependencies](FIXED52_CONSUMER_DEPENDENCIES_2026_12_30.md), [diagonal derivative formulas](FIXED52_TRIANGLE_DERIVATIVES_2026_12_30.md), [mixed-core Lean delivery](../zero-modes-claude-mixed-20261230/MIXED_CORES_AND_RECORDS_2026_12_30.md) and [Casimir reductions](FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md).

## 1. A shared calculation for both angular families

In the gauged basis of BlockArrays, write S_k for the six-bit words of occupation k. There are four blocks, each made of two triangles. The seed occupies only S_k^4 for k=0,…,6. Its integer arrays are symmetric in their four arguments, including odd k. The script checks each adjacent transposition directly. This is symmetry of coefficients in the stored basis. A permutation acting on the original fermions can have a sign.

Each of the nine active K operators is the same one-block map summed over the four positions, with a scalar depending only on k. Thus the symmetry extends to their words and polynomial derivatives. In particular it applies to the mixed cores by the u_cd construction in the Assistant's `tools/gram_values.py`. The script reconstructs those six u_cd from the compressed seed, with exact divisibility checks and maximum absolute entry 60. It uses the normalization of [CoreValue.lean](../zero-modes-claude-mixed-20261230/lean/CoreValue.lean), with κ equal to 1, 8/√2, −416/(55√2), respectively, and a power of √2 for each array step. Cubic derivatives use exact centred interpolation at offsets ±1,±2. The power recurrence differentiates both the field and its input. Euler's identity is checked for every core at every fixture.

Write n_k=binom(6,k). Sorted quadruples require binom(n_k+3,4) coordinates. For inner products, weight a sorted quadruple by 4! divided by the product of factorials of its multiplicities. The 263844 possible ordered coordinates over all equal-occupation sectors become 15229 sorted coordinates. The largest k=3 array falls from 160000 to 8855. These counts describe the coordinate spaces, including zeros.

### Local tables for rotations, colour and Btn

Use the literal signed gamma rows and the previous D(M)=θᵀMθ convention. For a row generator use γ_i γ_j ⊗ I, for a colour generator I ⊗ (e_cd−e_dc), and for each coefficient of B_(i,c) use the skew part F−Fᵀ with F=γ_(i_a) γ_i ⊗ e_ac. The factors 1/4, 1/2 on generators, the active 2×2 inverse and the factor −1/2 from moving B to the left in the frozen β pairing are as in §5 of the derivative note. Three diagonal derivatives, six active off-diagonal derivatives and three spare representatives with multiplicity six account for all 27 directions. The operators share the input arrays, the derivative arrays and the weighted inner products.

A basis detail matters. Flatten V from `triangle_frame.json` in triangle order. Its full inversion set differs from the stored `inv` by the eight within-block pairs (3j+c,12+3j) with j=0,…,3 and c=1,2. In grouped Jordan–Wigner order the remaining local exponent is therefore the sum of the stored triangle phases plus twice the occupied-pair count of those residual inversions, modulo four. Assuming the full inversion set was stored failed the exact test. Each adjacent one- or two-block operator has even fermionic degree, so external parity strings cancel. The code checks the individual local matrices using 64 or 4096 input states, including equality between the different locations of the same local map.

All 30 active generator and B coefficient maps tested preserve each block occupation. They act on the same sorted quadruples. For spare row 1 the twelve maps split into identical two-block maps on (0,1) and (2,3). On equal input occupation each changes both occupations by +1 or both by −1. The local map commutes with exchanging the two blocks on this input subspace. A stronger assertion on every possible local input failed and is unnecessary. These finite properties are checked for the literal matrices. The extension to the other five spare rows uses the stabilizer of the diagonal in the contracted scalar pairing.

### The adjacent-level interference term

Let h be a sorted pair of states in S_(k+1), and l a sorted pair in S_k. At output (h,l) two contributions coexist. For a bilinear D, let T be its local two-block table, and A_k the symmetric source. Then
```
O_D(h,l) = sum over ordered q in S_k² of T[h,q] A_k(q,l)
         + sum over ordered q in S_(k+1)² of T[l,q] A_(k+1)(h,q).
```
The two orientations have identical entries by exchange of the two pairs. Weight each sorted output by 2 mult(h) mult(l), where mult is 1 for identical entries and 2 otherwise. The inner product sums the products of real parts and of imaginary parts. This gives 55482 output coordinates instead of 392544, with a largest adjacent-level group of 25200. The input and output counts are per vector before separating complex components.

The two terms must be added before contracting. The deliberate control separates even-k and odd-k sources and omits their interference. At (1,2,3) it breaks **all 72 parity-allowed τ records and all 128 parity-allowed β records** in the archive. This also explains why treating the two incoming occupation levels as orthogonal fails.

For a native implementation the same formula works without sorting. Regard A_k as a square matrix indexed by ordered pairs. The two terms are a rectangular left multiplication and a right multiplication by a transpose. The largest single rectangular output has 20²·15²=90000 entries. This option avoids certifying general permutations of packed digits. Benchmark it against sorted-pair indexing on a single adjacent-level group before choosing a native representation. No kernel performance estimate is inferred from Python.

[The ordered-pair pilot](triangle-angular-20261230/pair_pilot.py) checks both largest adjacent groups, k=2 and k=3, at (1,2,3), spare row 1 and colour 0 on the S power-6 array. It independently applies the rectangular left and right maps and compares every entry in both complex channels against the sorted output for the rotation and B. Both agree. In each of these two groups the unnormalized rotation norm square in one orientation is 437970313186773462454272, including a cross term of −990376756113989960171520. The [pilot receipt](triangle-angular-20261230/pair_pilot.json) records these before the physical normalization and derivative factors. Their equality across the two groups is an observation on this example only.

## 2. Reversing β and recovering low-degree τ by divergence

Let P,Q denote section polynomials, without their Gaussian profiles. Write G=XᵀX, s=tr G, u the sum of principal 2-minors, v=det G. Define vector fields
```
U_e = Re⟨P, ∂_e Q⟩
W_e = Re⟨P, B_e Q⟩ / 2.
```
Use N and T for the frozen symmetric colour contractions of U and W, respectively. This division by two on W alone matches the frozen t and β conventions. The linear field B_e=Σ_p x_p B_pe has B_ee=0, and each B_e is skew adjoint. Differentiating yields
```
β(P,Q) − β(Q,P) = div W
τ(P,Q) = div U − Re⟨P, ΔQ⟩.
```
For either vector field, spatial and colour equivariance recover the field from the symmetric contraction. At a generic positive diagonal, spare-row rotations force spare components to vanish and simultaneous row/colour double sign flips force off-diagonal components to vanish. Hence XᵀU and XᵀW are symmetric there. Transport by rotations, then polynomial continuity, extends the result. In particular if the frozen contraction is aI+bG+cG², each scalar polynomial in s,u,v, the vector field is
```
X [d adj(G) + b I + c G],     d = a/v.
```
The script verifies v divides a in every N and T list. Equivalently the zero eigenvalue at rank two forces the constant term to vanish on an open set of (s,u) at v=0. The displayed reconstruction holds on full rank by multiplication with G and everywhere by polynomial continuity. A native proof must cover the actual equivariance of the vector fields, including B, and the domain extension. Equality of a symmetric contraction alone is insufficient for arbitrary vector fields.

For the three summands the divergence operator is
```
D(a,b,c) = 7u d + 2v(3 d_s + 2s d_u + u d_v)
         + 27 b + 2(s b_s + 2u b_u + 3v b_v)
         + 13s c + 2((s²−2u)c_s + (su−3v)c_u + sv c_v).
```
Indeed div(X)=27 and div(XG)=(9+3+1)s by the coordinate product rule. As 2 X adj G is grad v, the first coefficient follows by summing squares of 3-minors of X. Each 2-minor occurs for seven choices of the remaining row, so Δv=14u. The remaining terms follow from the gradients of s,u,v and Cayley–Hamilton. This formula reproduces β−βᵀ in all 256 ordered entries. The wrong sign fails on 108 of them.

For τ use symmetry to place the lower degree on the right. With w the normalized seed, the Casimir and sandwich formulas give
```
Δ(Yw)=0,   Δ(Y²w)=1440w,   Δ(Y³w)=3992Yw,   Δ(sYw)=58Yw.
```
Here 3992=2(644+720+632) and 58=2·27+4. Combine with the actual row coefficients. The even pairing with w is assembled from the pure and mixed moments by self-adjointness of Y. The odd pairing with Yw uses the degree-one mass row and its nonzero coefficient. No Φ/H₃ occurs on the right at degrees one through three. The degree-one β case is the earlier Ward formula β(P,Q)=−8 M(P,Q). These arguments are analytical unless directly covered by a prior native theorem.

## 3. Fifty scalar input polynomials suffice given the directional and moment data

The sections at width 1 and degrees 1,2,3,4,6 are combinations over rational polynomials in s,u,v of the width-0 sections. Descending by powers of Y eliminates the leading pure-S term each time. The script verifies zero remainder at the level of literal row coefficients. This relationship concerns the section polynomials only. Keep both Gaussian profiles in the trial.

Eleven generators remain, namely all eight width-0 sections and the width-1 sections of degrees 5,7,8. Eliminate a scalar multiple fP on the left by
```
τ(fP,Q)=f τ(P,Q)+∇f·U(P,Q),
β(fP,Q)=f β(P,Q).
```
The correction is 2 tr[(f_s I+f_u(sI−G)+f_v adj G)N(P,Q)]. Use τ symmetry or the β divergence relation to reverse a pair whenever needed. Opposite parity gives zero by the earlier native parity result. After the low-degree steps, τ needs four odd and four even generators, giving 10+10 unordered entries. β needs five odd and five even generators, giving 15+15 entries in a chosen orientation. This is a sufficient set, with no assertion of minimality. These 50 inputs have 296 nonzero rational coefficients (113 τ, 183 β). The 50 inputs do not include the upstream directional and moment data or the proofs of the reduction laws.

The Python implementation evaluates the 50 selected polynomials directly from the block calculation with ten fit points and two new excluded points (1,4,6) and (2,3,7). This mode reads no archived τ or β answers. It still computes shared core Gram matrices, so the reduced pair count alone implies no speedup. The separate reducer constructs all 512 ordered entries before it opens the old angular answer for comparison. The direct all-record mode also reconstructs all 392 archived entries, 881 nonzero coefficients, matching the earlier raw sparse computation. The routes share the infinitesimal equivariance formulas, gamma convention and seed. Parity zeros are supplied by the parity law. These checks cannot replace a native source binding.

## 4. Reproduction and next native decision

Use Python 3.10+, NumPy 2+ and SciPy with assertions enabled. From the repository root run
```sh
set -eu
D=research/zero-modes-20261223/triangle-angular-20261230
T=$(mktemp -d)
(cd "$D" && sha256sum -c sha256.txt)
python "$D/angular_blocks.py" > "$T/angular_blocks.json"
python "$D/angular_blocks.py" --selected > "$T/selected.json"
python "$D/pair_pilot.py" > "$T/pair_pilot.json"
python "$D/divergence.py" > "$T/divergence.json"
python "$D/reduce_pairs.py" > "$T/reduced.json"
for name in angular_blocks selected pair_pilot divergence reduced; do
    cmp "$D/$name.json" "$T/$name.json"
done
```
The reducer reads the committed selected.json. The --selected invocation regenerates it for byte comparison. No downloaded build artifact is needed for these calculations. See [the scripts and receipts](triangle-angular-20261230/).

The current ν/t/v work can finish unchanged. Afterwards first test the two incoming maps at k=2 and k=3 for one spare row at (1,2,3), checking the interference term explicitly. Compare native cost of a small rectangular packed contraction with a sorted version. If proving the divergence bridge costs more than evaluating all pairs from shared Gram matrices, the full direct route remains available. No change to the Hardy endpoint or to the evidence labels.
