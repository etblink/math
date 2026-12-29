# Can external proof objects witness a BFSS zero mode?

December 29, 2026. Analytical deduction at `82b2e5946f5888565622074044f8b8a841b97a0e`, with synthetic exact controls. No Lean run, independent review, new BFSS evaluation or qualification.

## What would count

An exact witness must be a nonzero square-integrable physical state annihilated by the original charges. An indirect certificate may instead supply an admissible singlet trial with weighted joint charge energy below 25/66 of its mass, by [weighted range duality](LOCAL_RESOLVENT_2026_12_29.md). For a new family one must prove the graph and invariance hypotheses. The qualified [BX implication](../computational/python-first-20261124/bfss-physical-implication/FIXED52_BX_AUX_ENDPOINT_GREEN_2026_12_21.md) concerns its own literal trial. A third route would be a bounded sequence with charge norms tending to zero and a fixed nonvanishing overlap against one fixed Hilbert vector. After a phase choice take a weakly convergent subsequence. Its limit is nonzero by that pairing and is killed by all charges by weak closedness of their joint graph.

I used the following interpretations of the owner's references. This is a targeted reading of descriptions and assessments, without a full proof replay.

- [Forced Navier–Stokes](https://openai.com/index/navier-stokes-solution/) and [simplified construction](https://arxiv.org/abs/2611.41379). A multiscale forced velocity field can suggest profiles. Blowup or a residual canceled by forcing does not give a homogeneous BFSS charge equation. For a sequence on escaping shells the pairing test fails by the L² tail of every fixed vector.
- [Four-dimensional pure Yang–Mills construction](https://openai.com/index/building-scientific-understanding-with-academic-communities/) and [committee statement](https://www.kitp.ucsb.edu/sites/default/files/3rd-Statement-About-Quantum-YangMills-Theory_Nov-9.pdf). Transferring a vacuum would require an actual map into the relative SU(2) fermionic space preserving nonvanishing and the kernel. Gauge symmetry alone supplies neither. No mass gap is used.
- [Riemann proof comparison](RIEMANN_REUSE_AND_LOG_SPECTRAL_MOMENT_2026_12_29.md). Arithmetic nonvanishing and Gram bounds suggest finite tests. Neither zeta zeros nor arithmetic tensors supply the BFSS domain or the charge estimates.

No such transfer map was identified in these sources. The following screen applies to any proposed conversion, including combinations of all three.

## Configuration inversion rules out a simple conversion

Use the charge decomposition Qα=Tα+Bα in the [source audit](../computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md), with Tα the entire constant-coefficient derivative term including its factor −i/√2 and Bα quadratic multiplication. Use Jψ(x)=ψ(−x) with **no** action on the fibre. This is independent of fermion parity. Then JTα=−TαJ and JBα=BαJ. No symmetry of H under J is asserted.

An exact zero mode cannot have definite J parity. Indeed Qαψ=0 distributionally, by core closure and local testing. For Jψ=±ψ, reflection and addition/subtraction give Tαψ=Bαψ=0 separately. The Clifford symbol of Tα squares to |ξ|²/2 times the identity, so the Fourier transform of ψ is supported at the origin. An L² vector with this property vanishes. This argument needs no separate weighted integrability.

For the trial test put M=‖ψ‖² and let A,B,C be respectively the squared norms of (rTαψ)α and (rBαψ)α and the real part of their inner product, using the sum divided by 16. These are temporary symbols, in particular A is **not** literalA. Work with Schwartz trials or limits preserving these individual norms. Then

    A ≥ (529/8) M.

Indeed for u=rψ the Clifford identity gives ‖Tαu‖=‖∇u‖/√2 by Fourier transform. Integration by parts against x/r² in 27 dimensions gives 25‖u/r‖² ≤ 2‖u/r‖‖∇u‖ (or first integrate off a small ball and pass to the limit). Thus ‖Tαu‖ ≥ 25‖ψ‖/(2√2). The product-rule term [Tα,r]ψ has norm ‖ψ‖/√2. Subtract and square to obtain the stated constant. Approximation in H¹ justifies the Lipschitz radial multiplier at zero.

Definite J parity forces C=0. Thus every nonzero such trial fails A+B+2C < (25/66) M, including any purely radial scalar profile times a constant seed. This does **not** imply zero overlap with the kernel. A mixed trial can have C only from the opposite-parity pairings between T and B. This points to the importance of keeping both even and odd polynomial components in candidate constructions. There is no general requirement of equal masses in the two parts.

## Remove the scale variable exactly

For ψ_s(x)=s^(−27/2) ψ(x/s), s>0, mass is fixed and the weighted energy becomes

    A + 2t C + t² B,     t=s³.

This uses homogeneity of the two terms and invariance of the physical and singlet conditions under positive dilations. For M>0 and B>0 some scale passes exactly when

    C<0 and C² > B (A − 25M/66).

The optimum is t=−C/B in the negative-sign case. For C≥0 the infimum is A, and B=0 implies C=0. In particular a necessary condition is

    −C/√(AB) > √(1−(25/66)/(529/8)) ≈ 0.997131706.

This is an angle in the weighted charge space, not a percentage of states or a probability. Under J the sign of C reverses, so if allowed one can first choose the better of ψ and Jψ. Reflection preserves gauge and rotation covariance since those actions on positions are linear. For parity-pure trials the sign choice is ineffectual.

[Run the Python 3 controls](checks/dilation_screen.py) for exact synthetic examples. They check square completion, sign, zero potential, strict equality and the numerical threshold. They do not evaluate the physical matrices. The next useful input from an external construction would be an explicitly equivariant mixed pair with certified M,A,B,C or a nonescaping approximate kernel sequence. Reuse existing FIXED52 work before new contractions. O5 remains open in native Lean.
