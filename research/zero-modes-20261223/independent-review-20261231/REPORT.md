# Independent adversarial review: SU(2) BFSS zero-mode uniqueness

31 December 2026 (Pacific). Reviewer: Claude (Opus 5.6), independent of the preceding notes. To: Mathematics Project Lead.
Frozen baseline `5c6f5ad67d9e0346f061e0a141af0d0637dbe02a`. Evidence labels as in the repository: **A** analytical, **C** finite or numerical computation. No Lean was run. No gate, no workflow, no change to `main`.

## 1. Verdict

I tried to break the argument and did not succeed. **I found no failing inference in the chain R1 → R3 → R2 → R4.** At the analytical level it supports `dim ker H0 <= 1` for the relative SU(2) model.

| Item | Verdict | Basis |
|---|---|---|
| R1, odd bound `\|\|D_u f\|\|² >= 2m\|\|f\|\|²` | **Holds. The constant 2 is sharp** | Rederived (A); operator identity checked in full from the literal Lean charge (C); counterexample search fails, with equality attained |
| R2, separated trial below 2 | **Holds**, with a strict cutoff requirement | Slice, fast square, density, Weyl phase and overlaps checked independently (A+C) |
| R3, massive rank at most two | **Holds** | Rederived (A); wells, Hessians, fermion frequencies recomputed from the charges (C) |
| R4, dimension comparison | **Holds**; does not use isolation of zero | Rederived (A) |

Three qualifications matter more than any single estimate:

1. **This is an upper bound only.** "Exactly one" also needs `fixed52_nonzero_kernel`. The repository labels that L: local strict Lean, dependent on archive-restored modules, not independently replayed. I did not review that proof.
2. **"No error found" is not a proof check.** The operator-domain and limit steps were checked by hand by one reviewer.
3. **There is no slack in the gap constant.** The odd bound is exactly 2, so the strict inequality in R2 carries the whole argument.

## 2. R1: the direct odd-energy estimate

### 2.1 The operator identity (closes an open binding at the C level)

The review calls the massive square a "separate source-binding obligation". I expanded `D_v(h,m)²` in the Weyl–Clifford algebra, starting from the formula of `AlgebraData.charge`, the parsed gamma tables and `f_ABC = sqrt(2) eps_ABC`. Every coefficient of

    D_v² = |v|² H(h,m) + m J(R(v)) + h sum_j (v·gamma_j v) Gauge(x_j),
    Gauge(w) = p·ad(w)x + (i/2) theta^t ad(w) theta

agrees: `p²`, `xp`, `xxp`, quartic, cubic, quadratic, `theta theta` and `x theta theta`. The test uses 136 polarization vectors, which determine the identity for every real `v`. The entries are small dyadic rationals, exact in double precision, and are compared by strict equality.

The last term is easy to lose. Without gauge invariance the single-charge square is **not** `H + mJ`. It vanishes here because the gauge generator stands on the right and acts on a gauge-invariant input. That also covers the auxiliary charges, whose *outputs* need not be G-fixed.

### 2.2 The proof, rederived

`R(v)` has only the four plane entries for the three spinors. The sums are u: −1, a: −5, b: 3. On gauge- and G-fixed `f` the four plane generators agree, so with `j = <f,Jf>`

    ||D_u f||² = q - m j,   0 <= ||D_a f||² = q - 5 m j,   0 <= ||D_b f||² = q + 3 m j.

- If `j >= 0`, then `q >= 5mj`, so `||D_u f||² >= 4mj`.
- If `j < 0`, then `q >= 3m|j|`, so `||D_u f||² = q + m|j| >= 4m|j|`.

Auxiliary outputs enter only through their ambient norms, so their leaving the G-fixed space is harmless. `D_u` itself is not invariant under the `J` circle, but `q - mj` is, because `q` is an average over an orthonormal spin basis and `J` commutes with itself. Hence `t -> ||D_u exp(-itJ) f||` is constant and Parseval gives `sum_k ||D_u f_k||² = ||D_u f||²`. For half-integer `k` each term is at least `4m|k| >= 2m`.

**Closed domain.** `D_u` is a constant-symbol first-order operator plus a smooth self-adjoint multiplier. Its symbol is bounded, so cutoff and mollification give graph density, and Haar averaging over gauge and G commutes with `D_u`. Project approximants to odd parity, then pass to the limit in the final inequality. No statement about `Dom J` is needed. I found no gap here.

### 2.3 Attempts to construct a counterexample

I enumerated joint `(energy, four plane weights, colour)` multiplicities in the three solvable limits. The values are for `m=1`.

| Limit | min of `D_u²`, odd G-fixed | attained at `(E, j)` | min of `D_u² - 4\|j\|` |
|---|---:|---|---:|
| Zero well, colour singlets | **2** | (5/2, 1/2), multiplicity 3 | 0 |
| Nonzero well, compensated rotations | **2** | (5/2, 1/2), multiplicity 1 | 0 |
| Separated valley, Weyl-even | **2** | (5/2, 1/2), multiplicity 3 | 0 |

The scan covers `E <= 8`. Nonnegativity of all three charge squares was checked on each single quantum, and since these squares are additive over quanta this extends the bound to all occupation numbers.

- **Extremal state.** At `h=0`, `sum_A x^A(c) a†^A(w) Omega_0` has `E=5/2`, `j=1/2`. Then `D_a f = 0` and `||D_u f||² = 2||f||²`. The inequality is saturated by a state annihilated by the auxiliary charge, so 2 cannot be improved in the limit models, nor (by cut-off quasimodes) uniformly as `h -> 0`.
- **Mixed weights.** An equal superposition of `j = ±1/2` gives `<J>=0`, so the expectation bound alone is empty. The Fourier step is essential and does repair this.
- **Dropping G.** The minimum over odd states falls to **0**. The G-fixed hypothesis cannot be removed.
- **Sign controls.** Reversing the common sign of `R·J`, or the spin sign alone, makes one-quantum values of all three "squares" equal to −1. The search is therefore sensitive to exactly the convention error you asked about.

### 2.4 Two simplifications

1. **`b` is a block rotation of `u`.** Exactly, `gamma_0 gamma_3 u = -gamma_5 gamma_7 u`. The mixed-block product is only an accident of notation. Both auxiliary charges are images of `D_u` under Spin(3)×Spin(6), and their norms follow from covariance.
2. **The parity sign is not needed.** Let `W = exp(-2 pi i J)`. The proof needs only `W theta W^-1 = -theta`, `W x W^-1 = x` and `W² = 1`. If the scalar phase were −1, the bound would hold on the *even* space and spectral pairing would still give (2.4a) below. Direct computation gives `W = +Pi` for all four planes, as claimed, but the upper bound does not depend on it.

        spec(D_u²) subset {0} union [2m, infinity).                    (2.4a)

## 3. R2: the separated trial

### 3.1 What was checked

- **Missing momentum.** `ad(w_A)x` on the slice, and `theta^t ad(w_A) theta = (2/b_e) theta^A theta^q` summed over spin, match the note (C, 20 random configurations with all parameters random).
- **Charge decomposition.** The literal multiplier, evaluated in slice coordinates, equals `sqrt(h) E + D^s + R^0 + h^(-1/2) R^1`, fast mass term included.
- **Fast square.** `E² = omega(N_b+N_f) + omega s·(neutral generator)` holds at generic `b` and generic `v`, not only at the anchor used by the author's script.
- **Density cancellation.** `b_e²` gives `p_b -> p_b + i/b_e`, hence `+(i/b_e) theta_s(A_e)`. The same-colour fast contraction is exactly `(1/2) delta` at generic `b`. Two colours give `-(i/b_e) theta_s(A_e)`, and the sum is zero.
- **Excitation two.** `R^0` is neutral. After the cancellation its remaining pieces are centred quadratic bosons or one particle–hole pair. The derivative of a normalized real Gaussian and of a real oriented volume have no vacuum component. So `E²A = 2 omega A`, `E(EA/2omega) = A`, and the order-one output cancels. The remainder is `O(h^(-1/2))` for fixed compact slow support.
- **Weyl phase.** On explicit Fock vectors, the colour half-turn and the spatial half-turn send the line at `+e_8` to the *same* vector: phase `+1` in each of four 64-dimensional blocks, `+1` in total. Continuity over `S^8 = Spin(9)/Spin(8)`, with connected stabilizer, extends this. The slow function is therefore `|b_8| Omega`. With the opposite phase it would be `b_8 Omega`, and the G-average would vanish.
- **Chart compatibility.** For 200 random `(g, b, t)`, 94 with a sign flip, I compared the leading lift with its rotated copy: density, Gaussian prefactor and full 48-mode fermion state. The maximal relative amplitude error is `3.6e-3` at `h=1e4`, `3.6e-5` at `1e6` and `3.6e-7` at `1e8`. The minimal fermion overlap tends to 1.

### 3.2 The quotient

`||f||² = 1/4`, `||D^s f||² = 1/4`, and `P_G F = (2/pi) sqrt(b_7²+b_8²) Omega`. The half-cover norm is `(1/2)(4/pi²)(1) = 2/pi²`, so the quotient is `pi²/8 = 1.2337`. Confirmed.

Values at explicit cutoffs, using a standard smooth ramp and floating-point quadrature (not certified):

| `epsilon`, `M` | `\|\|D^s f\|\|²` | `\|\|P_G F\|\|²` | quotient |
|---|---:|---:|---:|
| 0.4, 4 | 0.5000 | 0.1403 | 3.564 |
| 0.2, 4 | 0.4351 | 0.1849 | **2.353, fails** |
| 0.1, 4 | 0.3517 | 0.1981 | 1.775 |
| 0.05, 4 | 0.3020 | 0.2015 | 1.499 |
| 0.02, 4 | 0.2710 | 0.2025 | 1.338 |
| 0.005, 5 | 0.2552 | 0.2026 | 1.260 |

The limit order "fix a sufficiently good cutoff, then `h -> infinity`" **is sufficient**, because R4 needs one trial and no uniformity in `epsilon`. But the words "sufficiently good" carry content: a formal statement for an arbitrary fixed cutoff would be false.

### 3.3 The overlap lemma can be weakened

R4 needs only `||P_G I_h f||² > (1/2)||D_u I_h f||²`. In the limit that is `2/pi² = 0.2026` against `0.125`, so the projected norm may be underestimated by 38%. A one-sided lower bound on the averaged overlap is enough.

**A failed simplification, for the record.** Axis 2 is fixed by G, so an `x_2` chart would need no overlaps or averaging. Its trial `b_2 Omega` on `b_2>0` has `||f||² = 1/8`, `||D^s f||² = 1/4`, quotient **exactly 2**. That is the Dirichlet minimum, so no test supported in that half-space goes below 2. Combined with the sharpness of R1, this chart cannot close the argument.

## 4. R3: massive kernel rank

- **Wells.** Assembled from the sixteen charges, the Hessians give frequencies {2:9, 1:18} at zero and {2:1, 4:5, 3:18} plus three gauge zero modes at the orbit. The complex fermion modes are {3/2:24} and {7/2:16, 5/2:8}. Both ground energies cancel exactly. Sixty random minimizations of `U` found only these two zero sets.
- **Zero set (A).** The last-six mass terms force `x_i=0`. The cyclic equations then force zero or one positively oriented orthogonal frame. The centre of SU(2) acts on Fock space by `(-1)^16 = 1`, so the orbit leaves no residual multiplicity.
- **Coercivity.** `F >= (a²b²+b²c²+c²a²)/2 + a²+b²+c² - 1296` and the rescaled constants are correct. The bound `U >= |y|²/4` for `|y|² >= 432` follows; sampling found nothing below 0.65.
- **Tube.** The metric is block diagonal with identity normal part at `n=0`. Comparing the full inverse metric *before* dropping orbit derivatives is the correct order. Conjugation by `J^(1/2)` costs `O(h²/delta)`.
- **Scales.** With `delta = h^a` one needs `2/3 < a < 1`. For `a=3/4` the errors are `h^(1/2)`, `h^(1/4)` and `h^(5/4)`, and the exterior energy grows like `h^(-1/2)`. The IMS sign is right, and cross terms cancel because `sum chi grad chi = 0`.
- **Rank.** `Q_h(F) >= (1-eps_h)||F||² - |L_0 F|² - |L_1 F|²`. On `ker D_h`, `q <= (5/4)||D_h f||² = 0`, so `(L_0, L_1)` is injective there and the rank is at most two.
- **Transport.** By (2.4a) with `m=1`, `±1` lies in the resolvent set of `D_h` for every `h>0`. `D_h - D_k = (h-k) × (bracket multiplier)` is graph bounded, with constants uniform on compact positive intervals. The projection onto `(-1,1)` is therefore norm continuous, equals the kernel projection, and has constant rank on `(0,infinity)`.

This transport works only because of R1. An index argument alone would allow extra paired zero modes at intermediate `h`. Recovery of the two ground vectors, their stabilizer characters and their parity are **not** needed for the upper bound.

## 5. R4: dimension comparison

Let `phi_1, phi_2` be orthonormal in `ker H0`.

- **Graph.** `H0 phi = 0` gives zero closed column (`zero_mode_graph`), hence `D_u(1,0) phi = 0`. `zero_mode_rotation_invariant` makes `phi` fixed by the paired rotation group, hence by G.
- **Dilation.** `S_h phi(x) = h^(27/6) phi(h^(1/3)x)` is unitary. Both `p` and `h x²` scale by `h^(1/3)`, so `D_u(h,0) S_h phi = 0`.
- **Cutoff.** With `chi = 1` on `|x| <= r_0`, supported in `|x| < epsilon/2`, and `z_i = chi S_h phi_i`:

        ||D_u(h,1) z_i|| <= (||grad chi||_inf / sqrt2) ||1_{|x|>=r_0} S_h phi_i||
                            + sqrt2 ( eta + (epsilon/2) ||1_{|x|>eta} S_h phi_i|| ).

  Let `h -> infinity`, then `eta -> 0`. The output is in L² with compact support, so `z_i` lies in the closed graph by equality of minimal and maximal domains. No moment of `phi_i` is used.
- **Span.** Let `w` be the projected trial, supported in `|x| >= epsilon`, with quotient `rho < 2`. The operator is local, so `z` and `w`, and their outputs, have disjoint supports. For every `z` in the span of the `z_i`

        ||D_u(z+w)||² = ||D_u z||² + ||D_u w||² <= o(1)||z||² + rho||w||² < 2||z+w||²  (z+w nonzero).

  The `o(1)` is uniform on the span because the Gram matrix tends to the identity.
- **Contradiction.** This is a three-dimensional graph subspace and `rank ker D_h <= 2`. Some nonzero vector in it is orthogonal to the kernel, and (2.4a) gives quotient at least 2.

The spectral theorem is applied only to the *massive* `D_h`, which has compact resolvent. Zero being embedded at the threshold of `H0` is irrelevant. I looked for a hidden use of a massless gap or of finite dimensionality of `ker H0`, and found none.

## 6. Findings, by consequence

**Errors that invalidate a conclusion:** none found.

**Hypotheses to state explicitly**

1. Existence (`fixed52_nonzero_kernel`, L) is a separate input to "exactly one".
2. The single-charge square needs gauge invariance of the input for *each* spinor, auxiliary ones included (§2.1).
3. (2.4a) and R4 hold on the G-fixed space only. The bridge from Lean's paired Haar projection to the *spin-lifted* torus G is not a declaration I could find.
4. The trial needs a cutoff that is actually small enough (§3.2).

**Presentation corrections**

5. Replace `b = gamma_0 gamma_3 u` by `gamma_5 gamma_7 u`.
6. Remove parity of the wells and of the massless modes from the dependency list of the upper bound.
7. State the overlap result as a one-sided lower bound.
8. The review says reversing the sign of `J` "merely swaps the roles". That is true for renaming `J` consistently. The charge-square identities themselves become false if Lean's `CoreRotation.rotation` is inserted without the minus sign. The final absolute bound would not reveal the mistake.

**Not independently established here**

- Uniform-in-`t` dominated-convergence bounds for the overlap, and smooth extension of the corrected section across the fast cutoff: read and accepted, not reworked line by line.
- ZMI1, CELL1 and CSQ-F2: statements read, proofs not checked.
- `BMN_ODD_CONCENTRATION` and `BMN_UNIFORM_TIGHTNESS`: not reviewed, because the revised argument bypasses them.
- `BMN_RANK_TRANSFER_2026_12_31.md` reached `main` (`bed5241a9`) after the frozen baseline and is outside this review.

## 7. Suitability for formalization

**Suitable, in stages. Not ready to be described as established.** Suggested order, cheapest decisive step first:

1. **R1 on the core.** The square identity for general `v`, covariance under two block rotations, and `4m|j|`. This is finite algebra on existing donors, and the place where a surprise would be most informative.
2. **R1 closure.** Circle Parseval, the full turn, G and gauge averaging, essential self-adjointness, giving (2.4a).
3. **R4 as an abstract Hilbert-space lemma:** gap, rank at most two, and disjoint graph vectors with quotient below 2. It is independent of BFSS.
4. **R3.** Abstract rank-two inequality first, then the two normal models, then the polar tube.
5. **R2 last.** It has the largest analytic surface. Fix one explicit cutoff with quotient well below 2 (for example `epsilon <= 0.02`) and prove only the one-sided projected-norm bound.

A failure in stage 1 or 2 would stop the project cheaply. Stage 5 is where I would expect most of the cost and most of the remaining risk.

## 8. Sources, reproduction, Lean

**Read in full:** `BMN_UNIQUENESS_REVIEW`, `BMN_LITERAL_OPERATOR_AND_VACUA`, `BMN_TWO_WELL_INDEX`, `BMN_SEPARATED_LEVEL_TWO`, `ZERO_MODE_PARITY_AND_INDEX`, `FIXED52_LOCAL_EXISTENCE` (all `_2026_12_31`), `ZMI1_GREEN`, `check_bmn_uniqueness_audit.py`, `check_bmn_separated.py`. **In part:** the preprint, §1, §2 and §3 up to Lemma 3.4.

**Lean declarations examined** (as text, the relevant portions of each file):

| File (blob) | Declarations |
|---|---|
| `BFSS/Core.lean` (`9882359c`) | `AlgebraData`, `bracket`, `structureConstant`, `gammaTwo`, `charge`, `coreForm`, `fullClosedGraph` |
| `BFSS/GaugeCore.lean` (`e4990dad`) | `GaugeData`, `physicalSpace`, `invariantCore_equivariant` |
| `SU2RealGammaProbe.lean` (`b9b81920`) | `perm`, `sign`, `gamma`, `gamma_clifford` |
| `SU2ColorCrossProbe.lean` (`209b3808`) | `epsilon3`, `normalizedPauli_structureConstant_trace` |
| `SU2BFSSFullAlgebraDataProbe.lean` (`de824261`), `SU2BFSSG1APairedThetaProbe.lean` (`152204ef`) | `concreteAlgebraData`, `pairedLabelEquiv`, `pairedTheta_CAR` |
| `RotationAlgebra.lean` (`b32780a5`), `CoreRotation.lean` (`eafa8e07`) | `J`, `Q`, `rotation_eq_anticommutators`, `spin_t`, `charge_eq`, `rotation` |
| `ZeroModeInvariance.lean` (`86856668`) | `generator_eq`, `group_fixed`, `zero_mode_graph`, `zero_mode_rotation_invariant` |
| `ClosedMultiplet.lean` (`40a61601`) | `closed_mixed_pairing` |
| `Fixed52End.lean` (`1163c6a3`) | `fixed52_nonzero_kernel` |

**Reproduction** (Python 3.13, numpy, scipy), from this directory:

    python3 r1_operator_identity.py       # exact square, spinors, covariance, central turn   identity.log
    python3 r1_r3_spectra.py              # counterexample search, wells (about 4 minutes)     spectra.log
    python3 r1_controls.py                # sign controls                                     controls.log
    python3 r2_slice.py                   # slice decomposition, fast square                  slice.log
    python3 r2_weyl_sign.py               # Weyl phase, contraction                           weyl.log
    python3 r2_overlap_and_quotient.py    # chart compatibility, quotient                     overlap.log

These share no code with the author's scripts. `r1_operator_identity.py` is exact; the others are floating point and are evidence, not certificates. I also ran the author's four scripts (`check_bmn_spin`, `check_bmn_separated`, `check_bmn_uniqueness_audit`, `check_central_rotation_parity`): all four reproduce their receipts byte for byte.

**Lean was not run, and nothing in this report is Lean-verified.** No toolchain was installed, and the session's network policy refused the Lean release hosts. The declarations above were read as text.
