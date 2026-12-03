# G18HBD54 R1 compact joint graph action candidate contract

December 3, 2026 Pacific. Baseline `aa39b5566cc73846ee79c40df75f12ca7ca841d0` on `etblink/math:main`.

G18HBD53 R3 supplies original invariant-core seeds for simultaneous graph approximation. The next proof uses the original plane pushforward and pullback of G18HBD27, the signed-word closure of G18HBD31, and the strong L² action of G18HBD32. For a joint graph pair `(x,z)`, the candidate returns `(U_g x, b ↦ ∑ c, S_g[b,c] U_g z[c])`. The product identity uses the row of the original spin matrix in each output coordinate. The theorem extends preservation along signed words to the same compact group element in every coordinate. Its closedness argument uses the original graph equality for symbolic algebra and gauge data.

The independent consumer checks membership for the explicit input and all sixteen outputs, stated on the original full-L² graph. The focused Lean check used Lean 4.34.1 and pinned Mathlib with simplified donor types. Strict native qualification awaits the complete source import build. Averaging the resulting graph pairs and proving convergence of the averaged representatives are later obligations.

| Item | Git blob |
| --- | --- |
| Native source | `b6f6a5b97f7433af6f9d0513543274a4eac18eda` |
| Independent consumer | `8310f5fb7362ebca22fecb66d678ec8092333ba6` |
| Manual strict workflow | `67f81cc73eeba6a59307dece04f7c0c3489d08a2` |

The preflight checks the exact approved full candidate SHA on `main`, the parent of the workflow correction, the Lean tree against the frozen baseline and both candidate source blobs. The gate builds the exact imports of G18HBD27 and G18HBD34, uses the pinned Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and separately checks three native roots and the independent consumer under strict warnings and the allowed axiom set.
