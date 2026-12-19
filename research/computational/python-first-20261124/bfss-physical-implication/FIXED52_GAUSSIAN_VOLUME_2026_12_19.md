# FIXED52 Gaussian profile overlaps

[Volume proof](local-exact/BFSSFixed52GaussianVolume.lean) · [Extracted trial test](local-exact/BFSSFixed52VolumeProbe.lean) · [Receipt](fixed52_gaussian_volume_receipt_2026_12_19.json) · [Sphere law](FIXED52_SPHERE_LAW_2026_12_19.md)

The constant insertion now runs from the sphere-averaged profile product on the 27-dimensional bosonic space to the exact rational replay value in local Lean. This is the Gaussian part alone. Actual mass and energy include additional contractions.

## Argument

For any positive definite real three-by-three A, factor the repeated matrix as $B^T B=I_9 ⊗ A$ with $|\det B|=(\sqrt{\det A})^9$. Euclidean volume passes to the indexed real product by the volume-preserving coordinate map. The matrix change of variables gives

$$
\int P(x)e^{-x^T(I_9 ⊗ A)x}\,dx =
\frac{\int P(B^{-1}y)e^{-y^Ty}\,dy}{(\sqrt{\det A})^9}.
$$

The transport holds for measurable real P under Mathlib's total integral convention. It does not establish integrability for arbitrary P. At P = 1 the numerator factors into 27 copies of the elementary Gaussian integral.

The half-sum of two profile quadratics gives the repeated precision matrix with $A=γI-hnn^T-kmm^T$, $γ=(a+c)/2$, $h=(a-b)/2$, $k=(c-b)/2$. Unit-axis Cauchy–Schwarz and $γ-h-k=b>0$ give positivity. The resulting nonzero integral proves integrability for each axis pair. Continuity of the determinant expression on the compact sphere product gives joint integrability. Fubini and the sphere law therefore evaluate the product of the two individually averaged profiles.

## Exact comparison

For b = 29/20, the table divides each overlap by the common factor $π^{13}\sqrt{π}/\sqrt b$. The extracted test proves all four entries by kernel reduction and the general overlap theorem. Each agrees with the pinned archive's scalar moment at zero exponents and zero matrix power.

| a | c | Rational coefficient |
|---|---|---|
| 29/10 | 29/10 | 5205248000000000000 / 471239894900049722734203 |
| 29/10 | 87/20 | 7194070220800000 / 5817776480247527441163 |
| 87/20 | 29/10 | 7194070220800000 / 5817776480247527441163 |
| 87/20 | 87/20 | 84992000000000000 / 471239894900049722734203 |

## Reproduction and limits

After building the sphere law and its dependencies, run `lean -j2 -o NAME.olean NAME.lean` and `leanchecker NAME` for BFSSFixed52GaussianVolume then BFSSFixed52VolumeProbe. The probe copies the pinned definitions into an isolated namespace. The receipt lists the Git blobs and axiom reports. For the archive comparison run the pinned Python script through the definition of moment, set widths from the manifest as Fractions and call the expression recorded in the receipt for i,j in {0,1}.

The full native import remains open. Next derive the polynomial moment identities for the transformed Gaussian and integrable bounds for exchanging the weighted integrals. The exact source numerator assembly and final native quotient still need proof. No CI dispatch.
