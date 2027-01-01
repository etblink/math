# BMN R1 finite identities, real-source binding and form comparison — 2026-12-31

Baseline: bed5241a907eb1404a3307a7962ff08e59389b33. Review and abstract
projection/rank transfer: 259b98bf02960998d55ad7f4ee6bfb5f7408c05f.
Local Lean (L), not qualified. No literal BFSS odd-sector gap or uniqueness
claim. The source-only FIXED52 existence replay is unaffected.

## Results
Seven modules, 45 printed declarations with only the three standard axioms;
all seven passed leanchecker. The integer certificates use kernel decide
with finite case divisions, not native_decide.

### Spin and real binding (BMNR1Spin, BMNR1Binding, BMNR1Unit)
The sparse integer definitions use the literal signed-permutation tables from
SU2RealGammaProbe.lean, blob b9b8192055c70f0d001d7982669b9823c55562ed.
The table is copied verbatim; gamma_entry itself is rfl to the original
imported real gamma definition, and gamma_act holds for every integer column.
u is the stored numerator of the unit polarization (divide by 2).
auxA is gamma0 gamma2 u, auxB is gamma0 gamma3 u.
- The three norms squared are 4; their normalized unitV norms squared are 1.
- auxB = -gamma5 gamma7 u, and all three fixing-torus differences kill u.
- Exact entire skew R tables, upper-plane entries as follows:

  | spinor | 01 | 34 | 56 | 78 | sum |
  | U | 2 | -1 | -1 | -1 | -1 |
  | A | -2 | -1 | -1 | -1 | -5 |
  | B | 2 | -1 | 1 | 1 | 3 |

  These are the real unit-spinor entries proved by unit_rotation_table and
  unit_rotation_sums. All other upper-plane entries vanish.
- Mass Gram and distinct ordered cyclic bracket/mass entries for all three
  numerator vectors, in both integer and actual real gamma forms.
- Full 16x16 doubled skew kinetic/mass contraction for each numerator,
  common term -12T and four planes: the real version of
  4C=-3|v|²T-sum_(i<j) R_ij gamma_i gamma_j.
- literal_gamma_row and literal_gammaTwo_row apply to AlgebraData N with
  M.gamma equal to the actual G; on distinct indices the gammaTwo row is the
  minus ordered product on the column. This fixes the sign of that part of
  AlgebraData.charge. The two paired model source declarations
  concreteAlgebraData_gamma and pairedAlgebraData_gamma were read but not
  compiled here, so the final concrete M consumer is not yet composed.

### Mass covariance (BMNR1Covariance, BMNR1CovarianceBinding)
All 4*9*16*16 entries of [gamma_p gamma_q,L_i] checked exactly on coordinate
spinors, then bound as a MATRIX equality for the original real gammas:
  [gamma_p gamma_q,L_i] = 2 L_p if i=q, -2 L_q if i=p, else 0.
This gives the infinitesimal mass-covariance identity in all four torus
planes, not the finite action or the full charge covariance. The spin
generator is half the product. No general-spinor quadratic identity or
all 18 within-block plane covariance theorem is claimed here.

### Form (BMNR1Form)
- Given the auxiliary positive forms q-5mj and q+3mj, 4m|j| <= q-mj.
- (4/5)q <= q-mj using just the first positive form.
- Every half-integer weight n+1/2 has absolute value >= 1/2.
- With j=(n+1/2)*s, s>=0, m>=0, obtain 2ms <= q-mj for each mode.
- With two HasSum (norm-square Parseval) identities, sum pointwise gaps and
  pass norm-square limits in graph approximation.
These conditional statements do NOT establish the physical Fourier
decomposition or actual core form identity. An expectation bound alone
does not suffice for mixed weights.

### Controls (BMNR1Controls)
Lean proves the reversed rotation sign and reversed cubic sign false, and
proves the scalar sharpness example q=5/2, j=1/2, m=1. The two auxiliary
forms are nonnegative but q-mj=2, below 3. This tests the comparison only,
not existence of an eigenstate for positive coupling. The three deliberately
false example statements in controls/FalseVariants.lean are also rejected
with the expected errors, no timeouts.

## Evidence and reproduction
Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52);
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The original Core and SU2RealGammaProbe were retrieved at the baseline,
matched their Git blob hashes, and compiled unchanged from source.
No other BFSS project or archived modules were used. The 7 new files were
strictly compiled in separate runs and leanchecker checked all new files;
Mathlib objects were reused. The donor gamma file already has its own
heartbeat/recursion options; no new module raises these limits.

The raw successful compiler/checker outputs and rejection log are in this
directory. To repeat, from the pinned Mathlib environment (LEAN_PATH set):
  bash replay.sh /path/to/etblink-math
The script checks the two donor source hashes, compiles from fresh copies,
checks exact axiom lists, replays the seven new modules and runs false
variants. Its constituent compile/check/control commands were exercised
in this session, but the combined script was syntax-checked only and not
run as a single clean invocation. No independent donor/Mathlib replay
or CI qualification was performed.
The hashes of the research source files and logs are in SHA256SUMS.

## Remaining work
The R1 algebra still needs the literal full core form:
- source binding of the mass multiplier and CAR/product-rule expansion,
  including the massless common mixed square and gauge cancellation;
- rotation-generator sign and actual torus representation/central full turn;
- circle norm invariance and Hilbert-valued Parseval of both the orbit and
  the charge output (Mathlib AddCircle scalar Parseval is a potential donor);
- self-adjoint realization and graph density of the gauge/G/odd core.
The scalar gap consumer is ready once these are supplied.
Do not treat R1 as closed until those steps reach the literal charge.
R2 separated trial still requires chart/overlap/tail/domain work; R3 small-h
rank bound and R4 cross-domain composition remain. No change to main.
