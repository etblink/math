# Fixed 52-row trial premises and clean replay

November 29, 2026 Pacific. Reviewed repository baseline `204b276290dfdf95bc33b9099f53404008c3bf80`. The current result for the original paired SU(2) Hamiltonian is **AUDITED_COMPUTER_ASSISTED_ARGUMENT**. This record makes the remaining source checks traceable and records a fresh exact integration replay. The original [analytical audit](FINAL_ANALYTICAL_AUDIT.md) and [computational certificate](COMPLETE_FIXED52_COMPUTATIONAL_CERTIFICATE_2026_11_28.md) give the detailed derivations and frozen inputs.

## Premises of the fixed-regulator argument

Let $H$ denote the original normalized paired physical Hamiltonian and $Q_a$ the original closed physical charges. In the calculation, $M$, $E_0$, and $E_s$ are the archived `mass`, `H`, and `aux` totals. They use a common positive normalization factor. Set $s=r^2$, $\delta=1/4$, and $w_\delta=\sqrt{s+1/16}$.

| Premise | Supporting evidence | Remaining independent check |
|---|---|---|
| **Original operator, common domain and normalization.** Every original $Q_a$ is self-adjoint, $Q_a^2=H$ with its natural domain and action, and the native charge form uses the factor $1/16$. | Strict CSQ-F2 and CSQ-F1. [Common-square qualification](../CSQF2_R1_GREEN_QUALIFIED_2026_11_27.md) · [Normalized native form](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSCSQF1OriginalNativeChargeForm.lean) | Reuse the qualified statements. Confirm the analytical review applies them to inputs in $D(H)$ when it needs $Q_a u\in D(Q_a)$. |
| **Literal trial, fixedness and weighted membership.** The normalized trial comes from the frozen 52-row, 12-core construction and belongs to the original weighted graph at $\delta=1/4$. | Analytical source derivation using the exact seed, literal polynomial order and frozen widths. [Trial manifest](../LITERAL_FIXED52_TRIAL_001.json) · [Admissibility audit](../LITERAL_FIXED52_WEIGHTED_ADMISSIBILITY_2026_11_28.md) · [Independent seed and Gram checks](audit_seed_gram_binding.json) | Check the source label correspondence and ordered $Y$, $\Phi$, and H3 terms, then gauge and compact-flow fixedness, positive mass, and decay required for the weighted graph and integration by parts. |
| **Reconstructed contractions extend to the required polynomial identities.** | Exact occupation-derived values, 13 fit fixtures, both excluded holdouts, and the finite support and rank checks in the [computational certificate](COMPLETE_FIXED52_COMPUTATIONAL_CERTIFICATE_2026_11_28.md). The [analytical audit](FINAL_ANALYTICAL_AUDIT.md#2-global-extension-and-actual-trial) supplies the equivariance and polynomial extension argument. | Review the global equivariance, degree and support claims that let the finite fits determine the intended contractions. The fitted values and holdouts support those claims on the recorded finite inputs. |
| **The integral measures the original weighted charge norm at the same regulator.** | The [weighted-form derivation](FINAL_ANALYTICAL_AUDIT.md#3-original-weighted-form-and-independent-integration) expands the original charges for weights $1$ and $s$. The [independent determinant-MGF calculation](audit_mgf_integral.json) checks the integration using the same occupation coefficients. | Audit the equality below term by term. Check the factor $1/16$, common normalization, Hessian cancellation, vanishing boundary terms and the signs of the $\beta$, $t$, and mixed $CV$ contributions. Check both weights before combining them. |
| **Exact positive margin.** $25M-66(E_s+E_0/16)>0$. | The fresh replay below and the [exact grouped output](reconstructed_grouped_integral.json). | The grouped arithmetic is reproduced from the archived reconstruction. Its use as a source charge bound depends on the weighted-form equality. |
| **Fixed space of compact flow and individual Hardy bound.** On the actual second-charge inputs $Q_a u$ for fixed $u\in D(H)$, the reciprocal multiplier estimate uses $\kappa=(36+8\sqrt{14})/25<66/25$. | [Compact-flow and closed-domain Hardy derivation](../COMPACT_FLOW_COLUMN_HARDY_SOURCE_AUDIT_2026_11_28.md) and strict [G16 coefficient identity](../G16_D1B3_R2_GREEN_QUALIFIED_2026_11_28.md). | Check literal finite covariance and its transfer to the original charge and graph domains, the reducing projection, and the form-norm limit through genuine intertwining columns. [G18HB stop record](../G18HB_R6_RED_ARCHITECTURE_STOP_2026_11_29.md) identifies the proposed narrow native diagnostic. |
| **Positive squared kernel projection.** The reciprocal pairing and range bound yield the conditional lower bound $1-(66/25)q_\delta$. | Strict [CERT-P0 pairing](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxCertP0OriginalReciprocalHilbertPairing.lean), [RD1B conditional source adapter](../RD1B_R1_GREEN_QUALIFIED_2026_11_28.md), and the projection identification in the [range-duality audit](RANGE_DUALITY_FIDELITY_AUDIT_2026_11_28.md). | Apply the fixed-trial and individual Hardy premises explicitly. RD1B supplies the nonzero kernel conclusion under its hypotheses, while the analytical range argument gives the stated projection bound. |

The first independent review should check, for the literal unnormalized trial $\psi_{\mathrm{raw}}$,

$$
\frac{E_s+E_0/16}{M}
=
\frac{1}{16\lVert\psi_{\mathrm{raw}}\rVert^2}
\sum_{a=1}^{16}\lVert w_\delta Q_a\psi_{\mathrm{raw}}\rVert^2 .
$$

Verify the two raw weighted identities against the original charge expression before taking the ratio. In the archived convention the $\beta$ and $v$ terms enter with $-1/8$ and the right-profile $t$ term with $+1/8$. An independent term-by-term check can identify a sign or normalization error even when both integration implementations agree on the same reconstructed inputs.

## Clean replay receipt

Recovered the complete 2,479,093-byte certificate ZIP at SHA-256 `049469a0b3fe72849708a001906412efdc8ed965958e4f2302804408eecf2608`. All 406 ZIP entries passed CRC, and the 405 manifest entries matched both their SHA-256 and Git blob IDs. In a fresh extraction, Python 3.12.14 and Node 24.22.3 ran the recorded receipt-level commands from `replay/`.

```sh
python3 replay_receipt_preflight.py reconstruction_13fit_2hold.json
node replay_reconstructed_integral.mjs > fresh_integral.json
cmp fresh_integral.json reconstructed_grouped_integral.json
python3 compare_final_integral.py
```

The preflight checked 175 raw pins, regenerated 75 canonical files and 15 audits, and rebuilt the reconstruction byte-for-byte at `aef623abeed41d60c3c5ce1462c26a4582364964`. Integration covered 256 ordered section pairs and reproduced `9c2fb0559bd8d38b1165adfad469c8791aa43a34` byte-for-byte. All 20 exact comparisons passed. The comparison script's canonical file matched `f24699e01c8b6a880f17c5c1b28496242ea359ba` byte-for-byte. Its printed JSON has different spacing and the same parsed values.

A separate Python `Fraction` reassembly from the fresh totals checked the strict margin again. It gave $q_\delta\approx 0.3771024470740196$ and a conditional squared kernel projection lower bound of approximately $0.00444953972458833$. The replay uses archived occupation receipts. Independent checking of the weighted source identity and its analytical domain remains the research priority.
