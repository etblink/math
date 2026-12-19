# First Gaussian Gram moment

[Lean source](local-exact/BFSSFixed52FirstGram.lean) · [Receipt](fixed52_first_gram_receipt.json)

For a positive definite real 3 × 3 matrix A and the product Gaussian with exponent −Σᵢ xᵢᵀ A xᵢ over nine color vectors, `gram` proves each entry

$$\int G_{ab}e^{-\sum_i x_i^TAx_i}\,dx = \frac92(A^{-1})_{ab}\,\frac{(\sqrt\pi)^{27}}{(\sqrt{\det A})^9}.$$

The unweighted Gaussian integral is the factor on the right, so dividing by it yields E[G] = 9A⁻¹/2. The proof first derives arbitrary-coordinate diagonal and off-diagonal moments, extends them to linear combinations, applies the earlier change of variables and sums the nine columns. Positivity guarantees invertibility and a positive normalizer. `covariance` gives the individual 27-coordinate second moments.

The local Lean build and leanchecker passed. The source uses the previous standalone Gaussian and moment modules. This proves the first Gram moment for fixed A. The trial's angular integration, higher Gram moments, complete source contractions and native endpoint assembly remain to be connected. No workflow was dispatched.
