# First Gram trace angular evaluation

[Lean source](local-exact/BFSSFixed52Trace.lean) · [Receipt](fixed52_trace_orientation_receipt.json) · [Previous sphere bridge and rational comparison](FIXED52_GRAM_SPHERE_2026_12_19.md)

For positive widths 0 < b ≤ a,c and unit vectors n,m, put γ=(a+c)/2, h=(a−b)/2, k=(c−b)/2 and Δ=(γ−h)(γ−k)−hk(n·m)². The theorem inverse_trace proves

$$\operatorname{tr}(K^{-1})=\frac1γ+\frac{2γ-h-k}{\Delta},\qquad K=\gamma I-hnn^T-kmm^T.$$

The proof expands the three-by-three adjugate and uses the two unit-vector identities. Positive definiteness ensures the denominators are nonzero.

For rational widths, trace_gaussian evaluates the normalized sphere-pair integral of tr(K⁻¹) times the 27-dimensional Gaussian normalization. The result is the previous common Gaussian factor times R(a,b,c;0,0,1)+(2γ−h−k)R(a,b,c;0,1,0), where R is rationalOrientation. This is exactly the expression checked for the four trial width pairs in the previous receipt. The factor 9/2 belongs to the Gram moment and is not included in trace_gaussian.

All three listed roots passed local Lean and leanchecker with only the standard axioms. The earlier averaged_gram theorem connects each individual Gram entry to the same matrix-valued sphere integral. A single Lean theorem assembling the trace from those entries, the remaining higher contractions, complete source mass and energy, and the native endpoint remain open. No workflow was dispatched.
