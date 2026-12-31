# FIXED52: directional and angular derivative contractions on the diagonal

2026-12-30 Pacific, Mathematics Project Lead. Baseline `2a7688e9ad615fd40a7dbc87e70f294347f556eb`, [joint triangle-core checkpoint](FIXED52_TRIANGLE_MIXED_CORES_2026_12_30.md). Claude is working independently on the native mixed-core source binding; this note does not interfere with that task.

Status **A+C**, not L or Q. We use the literal source convention of the O5 consumer and original seed, not an adapted model. All mass/y source polynomial reconstructions from the previous note are retained. The current native premises (636 of 1024 mass/y/tau/beta ordered pairs) are unchanged. No zero mode, full native O5 premise, actual positive overlap, new gate, or qualification is claimed. The original FIXED52 target and conditional sharp-Hardy endpoint remain in force.

## 1. Source conventions and symmetric matrix shape

Read the actual O5 hypotheses in [BFSSFixed52NativeABridge.lean](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeABridge.lean), blob `f2638360504029fdcfa46dd28a118286e3057668`; [KineticBridge](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52KineticBridge.lean), blob `ccfa6b78084b79f04dd9b5283604e5533a1cf370`; [CorrExpand](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52CorrExpand.lean), blob `c7dcd354d12e3224f45c227cf8a42d8126b53873`; [NativeAOps](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeAOps.lean), blob `fa1853909b6162ccbd3d9230914c5021c8eddb71`. In the following, P,Q are the actual literal section polynomials (without Gaussian profiles), with real inner product. Write d=(i,a), e=(j,b), Y=Z/√2, K_p=X(M_p)=iD(M_p), D(M)=θᵀMθ, M_(i,a)=γ_i⊗E_a, E_a(b,c)=ε_abc. Define

    nu_native(j,k) = Σ_i x_ik Re⟨P, ∂_(i,j) Q⟩,
    t_native(j,k) = Σ_i x_ik Re⟨P, B_(i,j)(x) Q⟩.
    tau_native = Σ_e Re⟨∂_e P, ∂_e Q⟩,
    beta_native = Σ_e Re⟨P, B_e(x) ∂_e Q⟩,
    v_native = Re⟨P, CVn(x) Q⟩.

Here B_e=Btn x e. By the Ward decomposition already proved in the previous branch (L),

    B_pe = D(F_pe-F_peᵀ), F_pe=γ_i γ_j⊗e_ab,
    B_e(x)=Σ_p x_p B_pe;
    B_pe = -[Y_p,Y_e]+2δ_ab R_ij+2δ_ij L_ab.

The consumer expects sym(nu_native), sym(t_native)/2, tau_native, beta_native/2, v_native/√2 as the archived polynomial coefficients with common N=1. In particular there is a factor of two for t and beta but **not** nu. This note's exact computations use those frozen conventions.

The global shape of the matrix families can be obtained without a general matrix-invariant theorem. For a continuous polynomial covariant section pairing, sym(nu_native) and sym(t_native) transform as symmetric color tensors and are spatially invariant. At diagonal x_(i_a,a)=a_a, i=(8,7,0), the simultaneous sign flips of two color labels and the corresponding spatial rows fix x and conjugate the tensor by those sign flips. For any off-diagonal pair choose one of its labels and the third, so the corresponding entry vanishes. A sign flip in a single spatial active row accompanied by a spare row makes every diagonal entry even in each a_j. Simultaneous color/spatial permutations permute the three entries; for entry j, the polynomial in t_a=a_a² is symmetric in the other two. Its elementary symmetric variables are s-t_j and u-t_j(s-t_j), so every diagonal entry is a polynomial in s,u,v,t_j. Reduce t_j³=s t_j²-u t_j+v to get the basis s^i u^l v^n t_j^p, p=0,1,2 with i+2l+3n+p=half degree. Generic distinct eigenvalues force uniqueness by the Vandermonde system. The usual diagonal reduction transports this comparison to all x by spatial rotation and color tensor covariance. Scalar families have the previously proved moment shape. The necessary actual color covariance and derivative/tensor bindings still have to be proved in Lean; do not infer native equality merely by matching finite rows.

## 2. Nu and t: reuse the 18 tensors unchanged

On this diagonal,

    frozen_nu(j,j)=a_j⟨P, ∂_(a_j)Q⟩,
    frozen_t(j,j)= -(a_j/4)⟨P,[Z,K_(i_j,j)]Q⟩.

The second identity follows directly from the Ward identity: for p in the three diagonal positions and e=(i_j,j), the two delta corrections vanish (at p=e the commutator vanishes too). Thus B_e= -[Y,Y_e]= -(1/2)[Z,K_e], then divide by two for the archived t. An equivalent scalar evaluation uses self-adjointness,

    ⟨P,[Z,K_j]Q⟩=⟨ZP,K_j Q⟩-⟨K_j P,ZQ⟩.

No extra operator family is needed. All K_j are the proved triangle local tensor matrices. For nu, differentiate the cubic coefficient tensors and powers directly:
    d_j(Z^p Q)=K_j Z^(p-1)Q + Z d_j(Z^(p-1)Q).
Also differentiate the literal scalar Gram factors s^i u^l v^n, not just the core. Every component stays in the old tensor sector; the prior coefficient phase and signed scale weights work because nonzero nu/t values have even total section degree. No additional sector representation or new fermionic word certificate is needed after the joint core binding.

Exact controls: every one of 4096 point/ordered-pair instances obeys Euler
    tr nu(l,r) = degree(r)·mass(l,r).
The radial t trace vanishes (B contracted with x is zero). Also t(l,r)=-t(r,l) from skew-adjointness. These controls are independent of the frozen coefficients.

## 3. The remaining v insertion is also a triangle calculation

Read literal potential definition in BFSSMOLL2G0OriginalPotentialBound.lean (blob `b5d5924f8f58d062e1a021b179961670765ce1c10`); use the same paired structure constant √2 ε and normalized Majoranas as LiteralGenerators, and Tn=√2 γθ in NativeClifford. Write Γ=γ8 γ7 γ0. At the diagonal, for each pair b<c, the two potential terms with indices b,c and c,b give √2 ε_(A,b,c) a_b a_c γ_(i_b) γ_(i_c) θ^A. In CVn=iΣ_d x_d Tn_d† B, d is independent of A; the d=A term has three distinct spin axes, and d=b,c are the repeated-axis terms. Summing the three choices yields

    CVn = 2 a b c X(Γ⊗I) - Σ_j a_j (s-a_j²) K_j.

This is an *operator* identity on the diagonal, without assuming a special seed. The script verifies all seven literal 48×48 skew-matrix coefficients by constructing gamma products and the color-slot matrices, skewing as F-Fᵀ. The literal Γ consists of eight [[0,-1],[1,0]] blocks in spin-paired order. Thus 2X(Γ⊗I)=48-4N_occ on the original packed masks, where N_occ is the total occupation number (not the common trial normalization N!). Directly, i t_even t_odd gives -(1-2n) with t=√2θ, and Γ's upper entries are -1. In particular CVn is NOT just the central triple product; omitting d=b,c gives the wrong v polynomial (observed at pair 0,1/0,2). The repeated-axis K terms are crucial. A second implementation defect (Python integer division used float by accident) was caught by the symmetry of v; the corrected script uses Fraction explicitly.

Both terms act in the triangle sectors. The K term uses the ordinary squared-scale weights. The occupation term is scalar on each sector; since the allowed v pairing has odd total section degree (the insertion is cubic), the old global K sign epsilon must be restored. For representative r use
    W_r^v = Σ_(sectors mapping to r) signed_scale² * epsilon * (48-4Σ_j k_j).
The exact eighteen weights are in the receipt. Eight of them are nonzero. Multiply by abc, divide by the common denominator squared as usual, and use the same per-family factors incl. extra √2 for the frozen v convention. No new source contractions are required. The earlier pure occupation-only guess is false; do not repeat it.

## 4. Every nu, t and v record reconstructed

Use all eighteen joint tensors from the previous checkpoint, with their rational normalization, full polynomial coefficient arrays, and literal rows. The script independently computes directional derivatives and the K commutators and occupation weights. For each point the core normalizations are tracked exactly, with gcd factoring and balanced integer products. Integer operations only, and Python Fraction for rational assembly. Data inputs are bound by pinned source blobs and the joint receipt's per-representative hashes. No adapted contraction modules or old frozen evaluation table used to generate values.

At the thirteen previous fit points, two excluded holdouts and extra anchor, independently reconstruct every record in these three families. Matrix fitting uses all three diagonal entries at the fit points and the basis of section 1; the exact elimination has full column rank in every required degree. Scalar fitting uses the elementary Gram basis. All holdouts and the extra anchor match.

| Family | Record count | Nonzero rational coefficient count |
|---|---:|---:|
| ν | 256 ordered | 1040 |
| t | 256 ordered | 1118 |
| v | 136 unordered | 376 |
| **Total** | **648** | **2534** |

All coefficients exactly equal the frozen records. See [directional.json](triangle-derivatives-20261230/directional.json). These are A+C source calculations, not new native premises.

## 5. Tau and beta: derivative in the twelve useful directions at a generic diagonal

Choose positive a_j with distinct a_j². Equivariance differentiates to the infinitesimal generator action. The precise row and color sign conventions can be proved from the CAR bracket [D(M),K(N)]=2K([M,N]), and checked on the actual vector field Z. For a row rotation in (i,j), let Rrow=D(γ_iγ_j⊗I)/4; it generates increments δx_i=x_j, δx_j=-x_i. For col rotation in (d,c), Ccol=D(I⊗(e_dc-e_cd))/2 produces δcol_d=col_c, δcol_c=-col_d. These normalizations are compatible with the previously proved generator bindings and the code checks the commutator on Z for every direction in the pilot.

For each of the three diagonal directions differentiate the polynomial as in nu (including its scalar row factors). For spare row i not among {8,7,0}, ∂_(i,a) P=Rrow(i,i_a)P/a_a. The stabilizer contains rotations of the six-dimensional spare row space, so the real contracted tau/beta value of each of the six corresponding directions for a fixed a is the same. Use one spare row i=1 and multiply by six.

For each pair d<c set u=(i_d,c), v=(i_c,d), R=D(γ_(i_d)γ_(i_c)⊗I), C=D(I⊗(e_cd-e_dc)) (note reversed color orientation), Δ=a_c²-a_d². Equivariance gives
    (R/4)P=a_c ∂_u P-a_d ∂_v P,
    (C/2)P=a_d ∂_u P-a_c ∂_v P.
Inverting,
    ∂_u P=(a_c R-2a_d C)P/(4Δ),
    ∂_v P=(a_d R-2a_c C)P/(4Δ).
Angular derivatives of scalar invariant row factors vanish. These formulas require nonzero a and distinct squares only for evaluation; the *actual derivative polynomial* is defined everywhere and, after global invariant shape is shown, equality on enough generic diagonal fixtures proves the polynomial everywhere, including repeated and zero singular values.

For beta use B_e=Σ x_p D(F_pe-F_peᵀ) directly, a sparse skew bilinear. Skew-adjointness gives ⟨P,B_e ∂_eQ⟩=-⟨B_eP,∂_eQ⟩. Thus compute bilinear actions only on the core fields themselves, not on their derivatives. There is no need to act on a huge differentiated word or new fixture-specific tensor. Use three radial directions, three representative spare directions (with multiplicity six), and six active off-diagonal directions. These account for all 27 Euclidean coordinates with original normalization. The angular derivative factors are rational and their denominators are kept exact.

The pilot at (123) computes all tau/beta values (parity-zero entries set by the proved parity law), matching all 392 records at that point (136 unordered tau, 256 ordered beta); see angular_pilot.json. It uses batched sparse integer bilinear matrices from literal packed Majorana pair actions on the existing 132002-coordinate support. Largest union of source-to-output coordinates: 556898, not the full 2^24 carrier. Gram matrices are exact integer sums, split into 20-bit signed limbs when needed; each int64 partial sum is bounded, and Python integer shift restores the sum. No floating point arithmetic, except recording approximate elapsed time on stderr. A slow initial int64 matmul attempt was stopped; row-contiguous exact einsum gives the same contraction with much lower cost. First pilot of optimized version took ~31s in this environment, not a Lean benchmark. No source-independent derivative check beyond the commutator identities, parity, symmetry and archive comparisons; the source-to-evaluation math remains A.

A native alternative to constructing the raw sparse matrix: after fermionic reorder by the eight triangles, a bilinear flips at most two local occupation bits. The old quadratic reordering sign P(m xor f)-P(m) is affine; in grouped order its external parity reduces to intervening triangle occupation parities (constant on a sector). The coefficient gauge changes only in endpoint triangles, so each bilinear is a signed local map on at most two tensor factors, between labelled occupation sectors. All other factors are identities. For each destination sector sum incoming source-sector contributions BEFORE contracting; unlike Z, these operators need not preserve individual sectors. This suggests an extension of TensorTree, exploiting the already bound joint coefficients, without ever constructing a general 2^24 array or assuming the previous 18 scalar weights alone suffice for angular contractions. No native timing or destination grouping certificate has been derived yet.

## 6. Reproduce from the checkout

Python 3.10+, NumPy >=2.0, SciPy; tested with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. Run with assertions enabled from a source-compatible checkout root. The temporary NPZs come from the preceding checkpoint, not from any external executable or cached Lean artifact. The directional script checks the four source blob identities and the joint receipt and its actual representative hashes; the angular script also uses the pinned original gamma, seed, rows and record inputs of moments.py. Use the earlier source-pinned generators to produce its input coefficients. The archived frozen records enter only as comparison targets after values have been assembled. The receipt JSONs carry the output, not a substitute for the native theorem. Timings on stderr do not affect the JSON.

```sh
D=research/zero-modes-20261223/triangle-derivatives-20261230
M=research/zero-modes-20261223/triangle-mixed-20261230
T=$(mktemp -d)
python "$M/phi_probe.py" --root . --save-coefficients "$T/phi.npz" > "$T/phi.json"
python "$M/h3_probe.py" --root . --save-coefficients "$T/h3.npz" > "$T/h3.json"
python "$M/joint_probe.py" --root . --phi-coefficients "$T/phi.npz" --h3-coefficients "$T/h3.npz" --save-representatives "$T/joint.npz" > "$T/joint.json"
python "$D/diagonal_directional.py" --root . --joint-representatives "$T/joint.npz" > "$T/directional.json"
python "$D/angular_derivatives.py" --root . --phi-coefficients "$T/phi.npz" --h3-coefficients "$T/h3.npz" --pilot > "$T/angular_pilot.json"
python "$D/angular_derivatives.py" --root . --phi-coefficients "$T/phi.npz" --h3-coefficients "$T/h3.npz" > "$T/angular_full.json"
for f in directional.json angular_pilot.json angular_full.json; do cmp "$D/$f" "$T/$f" || exit 1; done
(cd "$D" && sha256sum -c sha256.txt)
```

The directional result was repeated with the added radial t control; all prior fields agreed exactly. The angular pilot and full run are distinct computations; no clean second full angular run, independent external review or Lean replay was performed.

## 7. Full angular reconstruction and next native work

The full run completed successfully. Ten distinct generic diagonal fixtures supply the scalar invariant design of full column rank (up to weight 8); two excluded holdouts (236,145) match the reconstructed polynomials independently of the fit. All 392 archived tau/beta records and all 881 nonzero rational coefficients match exactly (see [angular_full.json](triangle-derivatives-20261230/angular_full.json)). Largest sparse output union over all fixtures is 556,898. The full run is an exact finite calculation; the global equality relies on the analytical covariance/shape derivation in this note, not on sample agreement alone. No new L or Q status.

| Family | Frozen records | Nonzero coefficients |
|---|---:|---:|
| mass (previous checkpoint) | 136 | 348 |
| Yukawa (previous checkpoint) | 136 | 348 |
| tau | 136 | 265 |
| beta | 256 | 616 |
| nu | 256 | 1040 |
| t | 256 | 1118 |
| v | 136 | 376 |
| **All seven** | **1312** | **4111** |

This closes the *computational reconstruction* of all seven frozen polynomial families, not their native source identities or the existence question. Ordered versus unordered record conventions follow the archive. The original trial's conditional endpoint and numerical slack are unchanged, and no new end-to-end O5 energy enclosure was calculated here.

Next native work, after the mixed core binding: (1) bind diagonal nu/t/v formulas and the symmetric color polynomial shape, reusing the same eighteen representatives; verify the exact v coefficients and occupation factors, preferably with a small reusable kernel certificate; (2) bind tau/beta equivariance to the literal section derivatives, with spare-axis multiplicities and denominators on the generic diagonal; (3) prototype local inter-sector bilinear transitions and validate against the preserved raw sparse fixtures before extending the certificate; (4) use the full-rank polynomial designs and covariance to close the consumer's remaining premises for all configurations. Do not retest already-proved parity or low-degree Ward identities or launch the legacy all-fixture full-carrier contraction. Reuse the original endpoint consumer once the native premises are in place. The native cost of the angular transition approach is not yet measured. Claude's current mixed-core assignment is unchanged.

## December 30 — mixed-core native binding and consumer dependencies

[Continuation](FIXED52_CONSUMER_DEPENDENCIES_2026_12_30.md). Assistant's mixed-core branch `089109138d885207d8bc5750890c21fca3d8f92f` integrated unchanged (L): all 512 ordered mass/Yukawa premises, 156 new; 62 source hashes and 18 joint tensor digests match the receipts. 792/1024 of the first four families now proved. New A+C dependency audit: ν product rule from proved mass halves directed checks; skew t cancels same-width pairs in the weighted energy. Full consumer first; aggregate fallback only if needed. Next ν/t/v and remaining degree-one β Ward pairs. Tau/beta angular work and literal margin remain open. No independent Lead Lean replay, gate, new Q, or zero mode.
