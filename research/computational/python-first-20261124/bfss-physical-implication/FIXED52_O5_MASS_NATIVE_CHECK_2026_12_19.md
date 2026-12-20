# FIXED52 O5 mass: native-convention exact check (common N = 1)

Date: 2026-12-19 (Pacific). Evidence label: **C** (exact computation at finitely many points). Not a Lean result. This does not prove the O5 mass hypothesis for all configurations.

## Question

The [mass bridge](FIXED52_MASS_BRIDGE_LOCAL_REPLAY_2026_12_19.md) proves `∫‖ψ‖² = N · massLoc` from one hypothesis, O5 mass: `rowPair l r = N · massPoly l r` on all 256 ordered section pairs, with **one common** `N`. Do the native cores satisfy it, and with which `N`? Before this check that was unknown. The frozen records come from the archived engine. That engine scales its integer core vectors per core and divides odd-parity pairs by an extra 2. A single `N` was plausible but not established.

## Method

The independent script is [`local-exact/o5_mass_native_check/`](local-exact/o5_mass_native_check/) (`o5_mass_native_check.py` blob `44387d3f…`, `ops.py` `4eb2715d…`, `h3tensor.py` `6f025a08…`). It uses no archived engine, action or reconstruction code.

* **Rows:** the 52 rows are parsed from the native Lean source (`BFSSFixed52LiteralFirstJet.lean`, blob `1fb46099…`).
* **Seed and gammas:** the integer seed (support 19,136, norm² 8,072,064) and the signed-permutation gammas come from the [first-jet control](local-exact/fixed52_first_jet_control.py). That control checked them against the Pauli words and the qualified anchor `K₀,₈ seed [41728] = −84i`.
* **Operators:** the native `originalTrialK = i Σ γ t t` acts by exact Majorana toggles. The family operators are transcribed from `BFSSFixed52PolynomialCores.lean`: `Y = Z/√2`, `Φ = (1/√2)(160s − Z² − B)Z`, `H3 = (1/(2√2·330)) Σ T K K K`. Here `T` is the literal `orderedH3Tensor`: color-symmetric cube, color trace removal, spatial trace insertion. The native seed is the integer seed / √8072064 (`originalSeed_eq_scaled_frozen`).
* **Exactness:** every core inner product is an exact Gaussian integer. The √2 and √N factors combine to rationals on same-parity pairs. Opposite-parity inner products are checked to vanish exactly.
* **Comparison:** at a diagonal fixture `x_{a,a} = d_a`, the script computes `rowPair(l,r)` for all 256 ordered pairs. It compares each with `massPoly(l,r) = Σ co sⁱ uˡ vⁿ` from the frozen `reconstruction_13fit_2hold.json` mass records (archive SHA-256 `049469a0…`).

## Result

| Fixture `(d₀,d₁,d₂)` | (s, u, v) | Pairs equal | Ratio native/frozen | Nonzero pairs | Seconds |
|---|---|---|---|---|---|
| (0,0,1) (canonical) | (1, 0, 0) | 256/256 | 1 | 128 | 179 |
| **(2,3,4)** (not a canonical fixture) | (29, 244, 576) | 256/256 | 1 | 128 | 1,057 |
| **(1,3,5)** (not a canonical fixture) | (35, 259, 225) | 256/256 | 1 | 128 | 1,066 |

At every fixture the native row-pair sums equal the frozen mass polynomials exactly, with **N = 1**. The 128 opposite-parity pairs vanish on both sides.

Negative controls at every fixture:
* Flipping the sign of row 1 leaves only 242 of the 256 pairs equal.
* Dropping the `1/330` of the H3 operator leaves only 180 equal.

The core vectors reach support of about 339,000 in the 2²⁴-dimensional carrier.

## Meaning and limits

* This is evidence that O5 mass holds natively with `N = 1`. If so, `gaussian_mass_bridge` gives `literalMass = massLoc` exactly. The common-divisor bookkeeping `330·16·(√2)^(D mod 2)·√8072064` in the ledger's O6 row is the engine-side form of the same normalization.
* The check covers diagonal configurations only. Extending it to all `X` needs gauge covariance of the cores (color: qualified in BI; spatial Spin(9): analytical) and polynomial identification in `(s,u,v)`. That extension is **A** and remains the open part of O5 mass, as for the other families.
* Two of the fixtures are new points that neither the fit nor the holdouts used. Agreement there is a genuine test of the frozen polynomials, not a replay.

Files: script, outputs (`out_*.json` with all 256 values and the core Gram matrix per fixture) and logs are in [`local-exact/o5_mass_native_check/`](local-exact/o5_mass_native_check/). Run: `python3 -I o5_mass_native_check.py ARCHIVE_ROOT BFSSFixed52LiteralFirstJet.lean d0 d1 d2 OUT` (Python 3.13.18).
