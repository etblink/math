# BMN mass column, finite turns and exact odd excess

Parent 1c44c7bc723b8cb422f20482165b91e4764c0723. Local Lean results
are conditional on their displayed hypotheses. The group action and
physical applications below are analytical and require review.

## Mass

With T = G0 G1 G2 and weights (2,2,2,-1,-1,-1,-1,-1,-1),
PotentialBasis.bracketMassMatrix has linear part
m sum_i w_i x_i G_i T. The subscript order in deformedPotentialCoefficients
is (fermion spin, charge spin). Contracting the latter with v gives
w_i G_i T v at each position. MassColumn proves this column equation,
the rearrangement of the fermion-first double sum into the position-first
linearField and its transport under h=s³ for every positive h. This
uses the original M.fermionAction, position, weightedK and weightedV.
The formulas agree on paper with BMNR1.realMass and BMNMassCore.massOp
using sourceP=position. The small named specialization in drafts has
not been compiled. Equality of the entire upstream deformedCoreCharge
and the angular development still needs the kinetic and potential bindings.

## Finite turns and signs

Set d=sqrt(2) theta and A=G_i G_j. For each color and nonzero upper
entry A_pq define K=A_pq d_p d_q. The CAR give K²=-1, and the 24
disjoint factors commute. The spin action is the product of
cos(t/4)+sin(t/4)K. Differentiation at zero gives -i times the spin
part of paperJ. Conjugation of d_p by its single incident factor gives
cos(t/2)d_p - sin(t/2) sum_q A_pq d_q. All other factors commute
with d_p. The orbital action pulls back by R(t) with x'_i=c x_i-s x_j,
x'_j=s x_i+c x_j (c=cos t, s=sin t). These formulas define a unitary
one-parameter group preserving compactly supported smooth inputs.

turns.py represents d by Pauli words i^r X^x Z^z on 24 modes, using
mode 3j+color and even/odd X/Y with the preceding Z string. This uses
the paired labeling and creation phase read from G1A and G4G. It checks
the CAR, all 1728 signed conjugation coefficients and the full product
at 2π in each of 36 planes. The product is Z on all modes, hence parity.
Reversing a single factor changes the answer in every plane. This
calculation uses the conventional occupation basis. A different ordering
of modes is transported by the corresponding fermionic change of basis.
It does not evaluate the full dimensional Lean matrices.

For each selected plane the finite charge column covariance is checked
for C_l=G_l and C_l=w_l G_l T by

    sum_k R_kl C_k^t S = S C_l^t,    S=cos(t/2)1-sin(t/2)A.

Indeed conjugating the coordinate, momentum and fermion columns gives
R, R and S respectively. With r=tan(t/4), multiplying by (1+r²)^3
leaves polynomial entries of degree at most six. Seven distinct integer
points prove each polynomial identity, and continuity fills the omitted
angle. The largest scalar in the cleared calculation is well within
int64 (even 9*16*100*2*10 < 300000). For the quadratic term use
S G_l S^t = sum_k R_kl G_k, which follows directly from the first
covariance equation by orthogonality. Conjugating the two gamma factors
then gives the two R factors for their commutator. This also covers
the diagonal zero. The sign in the column is fixed by transposing
the charge-spin row as in the mass computation.

The four rotations commute since the spin commutator is the Clifford
action of the matrix commutator, zero for disjoint planes (alternatively
conjugate the second bilinear by the first spin action). Their full turns
are identical, so differences have period 2π. Gauge conjugation rotates
the two color labels in each spin bilinear by the same orthogonal matrix
and cancels after summation. For the distinguished spinor, equality of
the four A actions implies the difference rotations fix it, since
S is a scalar polynomial of degree one in A. Thus the fixed conditions
are consistent with the charge action. These steps are paper arguments.

## Input modes and the graph

On a difference-circle fixed vector, commutation gives U_ij(t)f=U_78(t)f.
Differentiate at zero on the smooth core. CircleDomain proves the
equal-generator implication and the sign for an orbit exp(-ikt) f.
For the displayed action differentiability in L² follows from smooth
coefficients on the common compact rotation ball and dominated convergence.

On the odd fixed subspace let U=U_78, and integrate exp(ikt)U(t) over
a normalized 4π period. Translation gives the eigencharacter and hence
idempotence and disjointness. The 2π sign removes integer frequencies.
The input projections are orthogonal by unitarity. To see completeness,
if y is perpendicular to all projected vectors of f, the continuous
scalar function <y,U(t)f> has all Fourier coefficients zero. Its Fejér
means vanish, hence it vanishes at zero. Taking y equal to the residual
from projection onto their closed span gives zero residual. Therefore
the orthogonal series converges unconditionally to f. Smooth input
averages remain smooth with support in a common ball by differentiation
under the integral. On this core a polynomial differential operator
passes under the integral. Polarize invariance of the distinguished
energy and change t to -t to get form symmetry of the projections.
Physical energy invariance still requires the common massless energy
and named operator bindings from the prior checkpoints.

GraphParseval proves an additional step. Finite form orthogonality
bounds the sum of squared norms of D P_n f. Real orthogonality makes
their vector series Cauchy. Write y for its sum. Subtracting finite
sums from the input and output gives (0,Df-y) in the closed graph
relation. Closability gives y=Df, hence exact energy Parseval. No
assumption about angular weights of the outputs enters. The theorem
restriction_closable proves the required property from
<Df,Dg>=<If,Zg>, which on the smooth core uses Zg=D²g in ambient L².
Testing solely against odd inputs would miss even outputs.

On the graph closure of the fixed smooth core each P_n extends by the
finite contraction in both norms. For every finite F the selected
auxiliary outputs on F have sum of norm squares bounded by the original
energy when m≥0. Applying that statement to differences gives their
continuous extension as a map into the Hilbert direct sum. The weighted
input components with factors sqrt(4m |k|) extend by the same argument.
The combined map is an isometry for the energy seminorm by the component
identity and graph Parseval. Continuity therefore gives equality on
this graph closure with no loss to a tail. Componentwise closedness of
the auxiliary operators identifies those limits. Identifying this
closure with any independently specified maximal physical domain still
requires a density argument. Nothing here proves uniqueness.

## Exact excess and evidence

ExactOdd proves a HasSum statement with k=n+1/2. Under the explicit
projection, input completeness, square testing and three component
form hypotheses,

    ||Df||² - 2m||If||² =
      sum_n (4m (|k|-1/2) ||I P_n f||² + ||C_k P_n f||²),

where C_k=A for positive k and B for negative k. The series includes
both signs. For m>0 the summands are nonnegative. This refines the
previous high-weight lower bound and makes the zero-excess criterion
two-sided on the stated inputs. No uniform gap follows at m=0.

The four Lean modules compiled incrementally with warnings as errors
using the preceding checked project objects, Lean 4.34.1 and pinned
Mathlib. All ten printed declarations used only the three standard
axioms, and stock leanchecker exited successfully on all four modules.
Earlier failures included the complex derivative lemma name, the
norm-square expansion and filter coercions for unconditional sums.
The combined fresh replay script is untested. Run bash replay.sh REPO
MATHLIB LEAN_BIN NEW_WORK. For only the finite checks use python3
turns.py REPO with NumPy. The local test used a fixture with the prior
check.py and its four pinned inputs. No qualification change.
