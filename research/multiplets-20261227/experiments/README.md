# Experiment: do the charges act on the RIS1 trial function like `kN`?

2026-12-28. Numerical, double precision. **Not evidence for a theorem.** It tests Lemma 1 of the [proof for the even labels](../EVEN_LABELS_PROOF_2026_12_28.md), step E1d of the [obligation](../PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md), before any Lean work.

[`first_order_charges.py`](first_order_charges.py) builds the real trial function `f` (seed `s`, filter `p`, phase `G`, gamma matrices of the repository) on the full `2²⁴`-dimensional fermion space, at points of the valley with `|x| ≈ r` and typical transverse size, and applies the original charge with exact derivatives. `k = 1`. [Output](first_order_charges_2026_12_28.json).

| sample | `r` | `G` | error, `W = 1` | times `r` | error, `W = N_a` | times `r` | control | `S_ij`, `i,j ⟂ n` | `S_{8j}²` |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 8 | 1.48 | 0.6596 | 5.28 | 0.9428 | 7.54 | 8.2 | 0.1409 | 2.0942 |
| 1 | 32 | 1.48 | 0.1222 | 3.91 | 0.2233 | 7.14 | 16.4 | 0.0160 | 2.2476 |
| 1 | 128 | 1.48 | 0.0304 | 3.89 | 0.0558 | 7.14 | 32.8 | 0.0020 | 2.2500 |
| 1 | 512 | 1.48 | 0.0076 | 3.88 | 0.0139 | 7.14 | 65.5 | 0.0002 | 2.2500 |
| 2 | 32 | 3.52 | 0.1671 | 5.35 | 0.1969 | 6.30 | 25.2 | 0.0248 | 2.2436 |
| 2 | 128 | 3.52 | 0.0414 | 5.30 | 0.0491 | 6.28 | 50.5 | 0.0031 | 2.2499 |

- *Error:* the largest `‖Q_b(Wf) − kN_bWf‖/‖f‖` at the point, over `b = 0, 5` and `a = 0, 1, 9`.
- *Control:* the same for `W = 1`, smallest over `b`, with the sign of the potential term of the charge reversed.
- *`S_ij`:* rotation generators built from the `N`'s, applied to `f`, relative norm. Predicted limits for the state `nn − 1/9` of 44: 0, and `9/4` for the square with `n`.

**Result.** The error falls like `1/r`, as Lemma 1 says. The control grows. The light state tends to the predicted one. The seed is killed by all generators tested up to `3·10⁻¹⁶`.

**Limits.** Two samples of the transverse coordinates, two of the sixteen charges, words of length 0 and 1, points where the cut-off is 1.
