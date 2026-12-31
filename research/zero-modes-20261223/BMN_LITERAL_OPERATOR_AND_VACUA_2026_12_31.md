# SU(2) BMN operator dictionary, fixing torus, and massive vacuum calculation

2026-12-31. Baseline `5cdf3fe9bd9e48a0f374a941922d7d93c111dade`. A (analytical) plus C (exact finite arithmetic). No new Lean theorem or qualification. This work is separate from the Assistant's source-recovery replay.

This continues [the Gemini assessment and odd concentration estimate](BMN_ODD_CONCENTRATION_2026_12_31.md). The comparison source is OpenAI, [The unique threshold bound state of the SU(N) BFSS model, September 24, 2026](https://github.com/openai/math/tree/main/preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026), §§2–3, specifically (2.1), (2.4), (2.6)–(2.8) and Proposition 3.1. We use the paper's previously retrieved text, whose extraction omits some displays, and reconstruct the missing spin and scalar expressions directly. The current direct web reopen failed. These calculations verify our proposed literal-source conventions; they are not a complete audit of that preprint.

## 1. Dictionary with the native charge (A+C)

All spatial and spin indices below are zero-based. Use the Euclidean coordinates of the paired `AlgebraData 2`. The Hermitian bracket in `Core.lean` is [X,Y]=-i(XY-YX); the orthonormal color basis has structure constants sqrt(2) epsilon(ABC), by `SU2ColorCrossProbe.lean`. Thus [x_i,x_j]=sqrt(2) x_i cross x_j. The paired gamma matrices and theta operators are those of `SU2BFSSG1APairedThetaProbe.lean`. The CAR is {theta_alpha^A,theta_beta^B}=delta_alpha,beta delta_A,B, and theta(w)^2=|w|²/2 for a fixed color.

For a real spinor v let

    T = gamma_0 gamma_1 gamma_2
    A_i(v) = gamma_i v
    B_ij(v) = -gamma_i gamma_j v  (i<j)
    L_i(v) = s_i gamma_i T v,     s=(2,2,2,-1,-1,-1,-1,-1,-1)
    D_v(h,m) = sum theta(A_i(v))·p_i
               + h sum_{i<j} theta(B_ij(v))·[x_i,x_j]
               + m sum theta(L_i(v))·x_i.

The signs in B follow from the row spin index in the literal `AlgebraData.charge`, gamma symmetry and skewness of gammaTwo; summing over both ordered spatial indices cancels the 1/2 in the literal charge. In particular D_v(1,0)=sum v_alpha Q_alpha on the original core. This uses the exact normalized Hermitian color convention, not a further color rescaling. The mass term is our reconstructed explicit BMN perturbation.

For a unit real v the new multiplication operator M_v = sum theta(L_i(v))·x_i has pointwise square

    M_v(x)^2 = (1/2) sum s_i² |x_i|² I ≤ 2 |x|² I.

This follows from the CAR and the checked Gram of the L_i. It also gives the uniform mass-multiplier bound for the averaged sixteen-charge column. The perturbation is gauge covariant, odd under the literal Fock grading and covariant under the spatial Spin(3) x Spin(6) subgroup. The finite spin covariance checks cover all 3+15 within-block planes, with their exact signs.

On the full smooth core the mass-dependent difference in the squared charge has three terms. Expanding the CAR and using the identities below gives the following expected operator identity on the invariant core, where H(h,0) is the common unit-spinor square there:

    D_v(h,m)^2 = H(h,0) + (m²/2) sum s_i² |x_i|²
                - 6hm <[x_0,x_1],x_2>
                + (3im/4) theta^t T theta + m J(R(v)),
    R(v)_ij = <gamma_i v, L_j(v)>,
    J(R) = p·Rx + (i/2) theta^t S(R) theta,
    S(R) = (1/2) sum_{i<j} R_ij gamma_i gamma_j.

Indeed the kinetic–mass cross term has scalar derivative part m p·Rx and the differentiated multiplier contributes -im theta^t C(v) theta with C(v)=skew(sum A_i L_i^t). The bracket–mass cross term is scalar: contractions with coincident spatial indices vanish by color invariance, and the cyclic coefficient for distinct i<j<k is <B_ij,L_k> + <B_jk,L_i> - <B_ik,L_j>. The two finite identities checked are

    4 C(v) = -3 |v|² T - sum_{i<j} R(v)_ij gamma_i gamma_j,
    cyclic coefficient = -6 |v|² for (0,1,2), 0 otherwise.

The symmetric part of the differentiated spin matrix contributes zero because its trace is sum <A_i,L_i>=0. The R matrix is skew, block preserving and its average over the 16 basis spinors is zero. Hence averaging the squared charges cancels the angular term. This recovers (2.4)'s BMN terms with the native massless convention. To turn this into native Lean, use the existing massless common-square and mixed-charge identities and operator product rule. The finite tests do not check those unbounded operators. The signed identification of the paper's J convention with the actual spatial and fermion generator remains a native binding task.

## 2. Fixing torus, with a rational unit spinor (A+C)

Put J1=gamma_0 gamma_1, J2=gamma_3 gamma_4, J3=gamma_5 gamma_6, J4=gamma_7 gamma_8. They are commuting skew complex structures. The projector

    P=(I-J1 J2)(I-J1 J3)(I-J1 J4)/8

has rank two. The exact checked spanning vectors (before normalization) are

    a=(1,0,0,0,1,0,0,0,0,0,-1,0,0,0,-1,0)
    b=(0,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0).

They are orthogonal, both have squared length 4, every J_q a=b and J_q b=-a, and gamma_2 acts as -1 on both. Take u=a/2. The connected torus G obtained from angles with sum zero fixes u: its spin infinitesimal action is (1/2) sum t_q J_q. There is no finite-component condition. In the original paired rotation action the non-star planes can be obtained by proper conjugation of star planes; precise group embedding and invariance of the new charge must still be bound.

Only four upper-triangular entries of R(u) are nonzero:

    R_01=2, R_34=R_56=R_78=-1.

Set R0=-(E_34+E_56+E_78), where E_ij has upper entry +1. On G-fixed vectors J(R(u))=J(R0)/3 since R(u)-R0/3 has coefficient sum zero. Under Spin(3) rotations of u the first-block part averages to zero and the other three planes remain unchanged. Hence the averaged square in that orbit is H(h,m)+m J(R0), whereas the chosen square is H(h,m)+(m/3)J(R0). Positivity of the orbit average gives

    ||D_u(h,m) f||² ≥ (2/3) q_h^m(f)

on the gauge- and G-invariant smooth core, once the square and generator bindings hold. Here q_h^m is the average of the sixteen massive squared norms. In particular this bound uses the actual torus, and does not assume full Spin(9) invariance for massive states.

## 3. BMN grading sign (A+C)

T is itself a signed matching on 16 indices. In the repeated-color 48-dimensional ordered native mode labels p=2(3 floor(alpha/2)+A)+(alpha mod 2), its Pfaffian is +1. The existing [central parity checkpoint](ZERO_MODE_PARITY_AND_INDEX_2026_12_31.md) identifies native parity with the ascending Clifford word Gamma_0 ... Gamma_47 for Gamma=sqrt(2) theta. In a matched pair (p,q) the sign operator is i T[p,q] Gamma_p Gamma_q. The ground of i theta^t T theta/2 chooses eigenvalue -1 in every pair. Their product equals Pf(T48) times the native Clifford word, since i^24=1. The ground therefore has native parity +1. Changing one pair sign reverses this conclusion, and changing all 24 signs is a blind test. This checks the convention at the level of the BMN mass vacuum itself (not merely a commutator). Thus the T-polarized exterior parity equals the native grade: both anticommute with the irreducible Majorana action, and the common vacuum sign fixes the possible overall scalar.

## 4. Concrete SU(2) potential and explicit coercivity (A)

The scalar potential is

    U_hm(x) = (1/2) sum_cyclic |h [x_a,x_b] - 2m x_c|²
             + (h²/2) sum_{i<j, at least one >=3} |[x_i,x_j]|²
             + (m²/2) sum_{i>=3}|x_i|².

Here cyclic triples are (0,1,2),(1,2,0),(2,0,1). Its cubic term is -6hm <[x_0,x_1],x_2>, as checked above. Suppose h,m>0 and put alpha=sqrt(2)m/h. On the 3x3 matrix with columns x_0,x_1,x_2 use signed singular values, since the potential is invariant under proper color and proper first-three spatial rotations. Write the nonnegative singular values as alpha a,alpha b,alpha c, a>=b>=c>=0. The lowest possible sign of the determinant term is the positive orientation. In that orientation the first sum equals (4m^4/h²) times

    F=(bc-a)^2+(ca-b)^2+(ab-c)^2
     = a²b²+b²c²+c²a²+a²+b²+c²-6abc.

Negative orientation increases this expression. If a>=6, 6abc≤3a(b²+c²)≤(1/2)a²(b²+c²). If a<6, 6abc≤1296. In both regimes

    F ≥ (a²b²+b²c²+c²a²)/2 + a²+b²+c² -1296.

Restoring the scales gives the simple global estimate

    U_hm ≥ (h²/4) sum_{i<j}|[x_i,x_j]|² + (m²/2)|x|² - 5184 m^4/h².

The first-three mass term in fact has coefficient 2m². The estimate is crude but controls every term in the common graph norm at fixed positive h,m. Also if |x|²≥432m²/h², either a>=6, which gives U≥m²|x|²/2, or the last six axes carry at least half the squared radius, which gives U≥m²|x|²/4. These estimates are purely for the scalar potential. The Yukawa matrix has norm O(h |x|+m); a fixed-coupling bound after absorbing this term is not uniform quantum confinement as h grows.

## 5. Two vacuum orbits and their normal oscillators (A+C)

All last-six coordinates vanish at a minimum. The cyclic equations h sqrt(2) x_a cross x_b=2m x_c force either the zero triple or three pairwise orthogonal equal-length positively oriented columns of length alpha. The color action factors through SO(3), so the latter constitute one compact gauge orbit, represented by x_a=alpha e_a. This verifies the two classical minima directly for SU(2).

At zero the bosonic normal oscillator has 9 frequency-2m directions and 18 frequency-m directions, so its energy floor is 18m. The fermionic matrix in the convention (i/2) theta^t B theta is B=(3m/2)T48. Each of the 24 canonical pairs contributes -3m/4 to the ground energy, giving -18m. The product ground line is even.

At the nonzero minimum, let A be the 3x3 variation of the first-three columns. The cyclic vector of brackets is sqrt(2) times the cofactor matrix. The derivative of h sqrt(2) cof(X)-2m X at X=alpha I is

    2m (tr(A) I - A^t - A).

The skew directions (dimension 3) are gauge tangents. On scalar matrices this is 2m, and on traceless symmetric matrices it is -4m. The last-six variations y each contribute h² sum |[x_a,y]|² + m²|y|²=9m² |y|². Thus the normal bosonic frequencies and multiplicities are 2m (1), 4m (5), 3m (18). The ground energy is (2+20+54)m/2=38m.

To evaluate the fermionic part define C48=sum_{a=0}^2 (e_a cross) tensor (T gamma_a), with factors reordered to the literal paired source labels. At x_a=alpha e_a the Yukawa plus mass matrix B satisfies

    2B/m = T48 (3I+4 C48).

Exact finite arithmetic verifies C48=C48^t, tr C48=0, C48²+C48=2I, and [C48,T48]=0. Its eigenvalues +1 and -2 have real multiplicities 32 and 16. Since T48 is a complex structure preserving both spaces, B has positive frequency magnitudes 7m/2 (16 canonical pairs) and 5m/2 (8 canonical pairs). The minimum fermion energy is -(16*7+8*5)m/4=-38m. The ground line is unique. Relative to T polarization precisely 8 complex modes reverse their ground occupation, so the parity is still even.

Both normal Hamiltonians therefore have a unique even zero line and strictly positive excited spectrum. On the nonzero vacuum represent the unbroken rotations by simultaneous spatial and compensating gauge rotations, plus the last-six spin group. The connected semisimple covering group preserves the normal operator and acts trivially on its one-dimensional ground line, because it admits no nontrivial continuous character. The gauge center acts trivially in the adjoint model. The zero vacuum uses the full connected gauge and block-rotation groups by the same argument. This is the analytical invariance argument; its exact lift to the project's compact rotation and gauge actions is still open. It is not a new index theorem: the small-h localization and norm exhaustion in §3.3, as well as recovery, must still be supplied.

## 6. Closure and positive-coupling Fredholm reduction (A, conditional on the core bindings)

The paper works with a closed maximal distributional charge. For the proposed D_v the principal first-order part is constant-coefficient, symmetric and the remaining multiplication polynomial is locally bounded and self-adjoint. Here is the short analytical domain argument to formalize. If f belongs to the maximal graph, cut it off radially at increasing radii. The commutator with the cutoff is bounded by a constant times the gradient, so the cutoff states converge in graph norm. On fixed compact support mollify the state: the constant derivative commutes with convolution, while the polynomial multiplier commutator tends to zero by local uniform continuity and the L² bound. This gives compact smooth approximants. The distributional maximal graph is the adjoint of the original symmetric operator, so equality with the minimal closed graph proves essential self-adjointness. Compact gauge and G averaging commutes with the charge by covariance, preserves smooth compact support and reduces the closure. No blanket assertion that the original physical Hamiltonian changes domain is needed.

Assume the square and covariance bindings on the invariant core. Combining §4 with the finite-dimensional linear Yukawa bound and absorbing it by the positive quadratic term gives

    q_h^m(f) ≥ (1/2)||grad f||² + (h²/4) sum ||[x_i,x_j] f||²
                   + (m²/4)||r f||² - C(h,m)||f||².

For a fixed m>0, take h in any compact subinterval of (0,infinity), so C is uniformly bounded there. The selected-charge coercivity in §2 and the obvious reverse estimate from its differential expression give equivalent graph norms for D_u(h,m) on the common invariant domain H¹ intersect {r f in L²} intersect {all brackets times f in L²}. Radial cutoff and radial mollification, followed by invariant averaging if needed, give density in the weighted Sobolev norm; the polynomial weights are bounded after truncation. [CELL1](../colour-cell-20261223/CELL1_CONTRACT_2026_12_23.md)'s qualified weighted compactness roots are direct donors. This proves compact embedding of the massive graph domain at fixed positive mass and coupling at the analytical level once those core bindings are in place.

The graph-bounded variation D_u(h,m)-D_u(h0,m)=(h-h0) times the bracket multiplier then yields norm-resolvent continuity on positive coupling intervals via the resolvent identity. Finite-rank spectral projections around zero and odd spectral pairing make the graded index constant on that interval. Counting it still requires the vacuum localization argument as h tends to zero. Passing to h=0 by substituting h=0 is not justified.

There is a separate simpler closure for the [odd nonconcentration estimate](BMN_ODD_CONCENTRATION_2026_12_31.md). Given an invariant smooth core approximating f in the selected massive graph norm, §2 applies to differences and gives convergence of the averaged massive charge column. Multiplying by a fixed compact radial cutoff gives convergence in the massless column graph by the product rule and the bounded mass multiplier on the cutoff support. This meets the domain requirement for applying the existing ZMI1 cutoff estimate after localization. It does not require any global moment of f, or equality of massless and massive operator domains. The half-integer norm bound still needs the central-turn operator binding.

## 7. Reproduction and transfer

From a checkout containing the pinned source blobs:

    python research/zero-modes-20261223/check_bmn_spin.py . --output /tmp/bmn-spin.json
    cmp /tmp/bmn-spin.json research/zero-modes-20261223/bmn_spin_receipt.json

The standard-library Python script parses the literal gamma tables and checks nine source blobs. For the homogeneous quadratic spinor identities it tests every unit coordinate vector and every sum of two distinct unit coordinate vectors (136 tests). Polarization recovers every coefficient exactly. It also verifies all cyclic triples, the torus projector and its basis, the covariance commutators, the polarization matching Pfaffian and the nontrivial-vacuum 48x48 identity. Reversing the linear mass sign changes the cubic coefficient; flipping one matching sign changes the grading. There is no floating point or use of 2^24-dimensional Fock matrices. Repeated receipt generation is byte-identical.

The most useful first native obligations are the literal D_v difference and square on core, the explicit u and torus, the grading and the invariant form coercivity. Prove the matrix identities generically where possible and bind the small integer tables; keep the large Fock carrier abstract until the final step. Then bind the cutoff graph transfer and fixed-coupling compactness. The small-h two-vacuum analysis is now reduced to ordinary normal localization in dimension 27, but no Lean implementation or independent review is claimed. The large-h separated-region compactness, corrected lift and uniform massive tightness remain the major independent obligations for uniqueness.
