# First Gram moment for the sphere-averaged trial profiles

[Lean source](local-exact/BFSSFixed52GramSphere.lean) · [Exact trace check](local-exact/check_gram_trace.py) · [Results and proof receipt](fixed52_gram_sphere_receipt.json)

For 0 < b ≤ a,c, `averaged_gram` proves that the integral of G_jk times the two individually sphere-averaged Gaussian profiles equals the normalized sphere-pair integral of

$$\frac92(K^{-1})_{jk}\frac{(\sqrt\pi)^{27}}{(\sqrt{\det K})^9},\quad K=\frac{a+c}{2}I-\frac{a-b}{2}nn^T-\frac{c-b}{2}mm^T.$$

The proof uses the fixed-precision first Gram moment, the previously proved weighted Fubini theorem, and the actual sphere-pair law. It applies to all nine entries and arbitrary allowed real widths. It does not evaluate the remaining angular integral in Lean.

A separate exact rational check considers the trace. The algebraic formula tr K⁻¹ = 1/γ + (2γ−h−k)/Δ with Δ = (γ−h)(γ−k)−hk(n·m)² gives two orientation coefficients from the earlier finite-sum expression. The script compares their sum with the pinned archive's I, j=1 routine for all four ordered trial width pairs. All four fractions agree. This check uses the same orientation finite-sum formula and is not an independent validation of that formula. The trace inverse identity and the connection between these Python values and the Lean matrix integral remain to be formalized.

The local Lean module passed leanchecker with the standard axioms. Full source mass and energy assembly and native endpoint remain open. No workflow was dispatched.
