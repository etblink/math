# SU(2) uniqueness through the massive charge and a local estimate for odd vectors

December 31, 2026. Analytical checkpoint, unreviewed. Baseline `b180b5f4b836d17026d171eb28b224d74647243b`. No Lean replay, new qualification or modification of the source-recovery work.

## What the report changes

Gemini's *Independent Mathematical Investigation of SU(2) BFSS Zero-Mode Uniqueness and the Non-Fredholm Index*, pp. 1–3, 25–27 and 36–40, proposes using the BMN upper bound before attempting the non-Fredholm index. The saved-file text extraction omits mathematical symbols in many displays. This is an assessment of that recommendation against the primary paper. The original report is not reproduced here. Its p. 2 discloses incomplete coverage of Sethi–Stern §§5–6 and of the auxiliary operator. Its rankings of formalization cost remain conjectural.

The primary source is OpenAI, [The unique threshold bound state of the SU(N) BFSS model, September 24, 2026](https://github.com/openai/math/tree/main/preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026). The repository's [December 23 audit](ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md) already points to this paper for rotation invariance. The new question here is how much of the proof is needed for the SU(2) upper bound when existence is supplied separately. The following checks are a targeted source reading, not a complete verification of the preprint.

- Use the gauge-invariant space fixed by the connected torus G of (2.7). In the paper's one-based indices the rotation planes are 12,45,67,89 and the four coefficients sum to zero. The chosen spinor u is fixed. Lemma 2.2 gives a form inequality, ||D_u||² ≥ (2/3) H, where H is the averaged charge form evaluated on the same vector. One cannot simply discard the angular term because u is fixed. Do not restrict the massive problem to the full Spin(9) singlets.
- Proposition 3.1 gives index p(2)=2 for h>0. Section 3 localizes near two inequivalent minima, the trivial representation and the irreducible two-dimensional representation. Normal frequencies, stabilizer invariance and localization all matter. Substitution of h=0 into a single free oscillator misses the second orbit. Continuity on positive coupling intervals alone does not count it.
- Proposition 5.2, equations (5.7)–(5.8), keeps an order-one charge output on the leading fast ground section. Its perpendicular part is removed with a reduced fast inverse and a correction of order h^(-1/2) in the state. A small change in state norm can change the charge output by order one. Any simpler lift needs a separate residual proof.
- Section 7.1 controls infinity uniformly as h grows. Compact resolvent for each h alone does not give this. Lemma 7.3 excludes odd near-zero states. Lemmas 7.4–7.5 recover the separated line and arbitrary finite lists of massless kernel vectors. No moment hypothesis on those vectors is needed.

## A smaller target for the odd gap

The following argument replaces the need to classify concentration at zero **for the odd-gap contradiction** if the stated domain and parity identifications hold. It leaves the large-radius and separated-region arguments open.

Write q_h for the average of the sixteen squared massless charge norms at coupling h and q_h^m for the mass-one average. Use the paper's normalization or absorb a fixed rescaling into the constants. Suppose f_h are gauge- and G-invariant, odd, unit vectors with ||D_u(h,1) f_h|| → 0 as h → ∞. Assume the closed-domain coercivity of Lemma 2.2, the product rule for a fixed radial cutoff, and the linear bound on the mass multiplier. Then q_h^m(f_h) → 0.

Choose η radial and smooth, equal to one for r ≤ 1, zero for r ≥ 2, between zero and one. Set g_h = η f_h. The difference of massive and massless charges is O(r) on this support. The cutoff commutator is bounded independently of h because only the derivative acts on η. Thus

    sqrt(q_h(g_h)) ≤ sqrt(q_h^m(f_h)) + Cη ≤ B

eventually, with B independent of h. This step needs the localized massless graph domain only. It requires no global moment bound on f_h.

For the single 7–8 plane in the repository's zero-based indexing let J denote the self-adjoint generator in the convention U(t)=exp(i t J), up to an immaterial overall sign. The [central-turn calculation](ZERO_MODE_PARITY_AND_INDEX_2026_12_31.md) gives U(2π)=Π. Take Π to agree with the BMN grading. This last comparison must be bound under the chosen spin and Fock conventions. For a radial χ, χg_h is odd and

    ||χg_h|| ≤ 2 ||J(χg_h)|| = 2 ||χJg_h||.

Indeed the spectral measure of J on an odd vector is supported on half-integers. Equivalently use the antiperiodic circle inequality. Start on the smooth core with its odd projection, then pass to the closed graph by the rotation estimate. The plane need not preserve the massive torus-fixed space, because this bound is on the full massless space after localization.

The [single-plane estimate, §2](ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md) gives for support in r ≤ ρ

    ||χJg_h|| ≤ sup(r |∇χ|) ||g_h|| + √2 ρ sqrt(q_h(g_h)).

Its constants are independent of h. Indeed for the unitary dilation S_h f(x)=h^(27/6) f(h^(1/3)x), the massless charge satisfies D(h,0)S_h=h^(1/3)S_h D(1,0). The radius becomes h^(1/3)ρ at coupling one, the charge norm gains the inverse factor, J commutes with dilation and r|∇χ| is unchanged. A different fixed normalization changes only the constant. The closed graph version and the precise constants have different evidence levels in the [December 23 handoff](RETURN_TO_RWE_LEAD_5_2026_12_23.md).

For 0 < R < ρ ≤ 1 use a smooth cutoff equal to one on r ≤ R, dropping to zero over the logarithmic interval, with sup(r|∇χ|) ≤ 2/log(ρ/R). This follows by integrating a smooth nonnegative density of integral one and maximum at most two on (0,1), then composing with log(r/R)/log(ρ/R). Thus

    ||1_{r≤R} f_h|| ≤ 4/log(ρ/R) + 2√2 Bρ.
    Taking ρ=√R gives 8/log(1/R) + 2√2 B√R → 0.

This is uniform over the tail of the sequence. It excludes **all** concentration at radii tending to zero, including intermediate scales, for odd vectors under the above hypotheses. It would fail for even singlets because J can have weight zero. Rotation invariance of exact zero modes alone would not justify this uniform conclusion.

## What suffices away from zero

Given that local bound, one only needs the following two further facts to contradict the hypothetical sequence.

1. Tightness at infinity. The norm outside radius M becomes uniformly small for sufficiently large M and h (Proposition 7.1).
2. On each fixed annulus bounded away from zero, along subsequences the norm is captured by a separated profile inheriting parity and G invariance, with zero effective charge. Off the commuting locus the norm vanishes. For SU(2) the only nonzero commuting stratum has two distinct scalar centers. There is no internal nonabelian block. The local estimates of §4 and Proposition 6.3, with the test argument of Proposition 6.5 and collision removal in Lemma 6.4, are the relevant targets. The limiting center oscillator on G invariants has only an even vacuum by §7.2. The odd profile must vanish. Weak convergence alone cannot replace local norm capture.

Fix the inner and outer radii so the two discarded norms are each below 1/4. The remaining annulus then carries at least 7/8 of the squared norm. A subsequence with zero norm there is impossible. This proves a uniform positive odd gap conditional on these inputs. The scalar-block case avoids an appeal to a lower-rank exterior estimate. The local annular proof still requires checking all dependencies before declaring Proposition 6.1 dispensable for this route. The argument makes no assertion about even near-zero concentration.

## Final dimension comparison

On the specified invariant space let D_h be the self-adjoint odd massive charge. An odd gap δ implies ker D_h is even and the gap transfers to its orthogonal complement by positive spectral pairing. With the index this gives rank P_h=2 for the kernel projection and ||(1−P_h)w||≤||D_h w||/δ.

Assume two orthonormal massless zero modes. Use their radial cutoff dilates from Lemma 7.5 and one separated corrected state from Lemma 7.4, all in the same invariant sector. The resulting three vectors have Gram matrix tending to I and charge norms tending to zero. The projected Gram matrix is the original Gram matrix minus the Gram matrix of the discarded components. The latter has operator norm at most the sum of the three squared charge norms divided by δ². Eventually the projected Gram matrix is positive definite, contradicting rank two. This only uses a finite triple. Existence comes separately from the local FIXED52 theorem. An auxiliary operator sharing the kernel and having a gap would by itself give no rank bound.

## Next test

Check the literal mass perturbation, torus spinor, parity comparison and coercivity on the localized closed graph. In parallel with future proof work, isolate a direct SU(2) annular compactness statement and quantify the corrected lift. Keep the non-Fredholm calculation as an independent comparison. No estimate of total Lean cost is yet justified.
