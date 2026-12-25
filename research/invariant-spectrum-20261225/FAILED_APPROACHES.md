# Approaches not used, and why

Kept so that nobody repeats them. Dates are 2026-12-24 and 2026-12-25.

1. **Averaging the CLA6 trial functions over rotations.** They sit in a cone of angle about `n^(-2)` around one matrix direction. The average loses a power of `n` in norm, the error gains only `1/n`. Fails.
2. **Following the leading singular direction** (the plan in the [light-types note](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md), Next, item 5). Needs a smooth choice of the top eigenvector of `xᵀx`, its sign, and cut-offs where the top eigenvalue is not simple. Not refuted, but not needed: `V/|x|` replaces `|x| |y|²` and a polynomial in the fermion mass term replaces the frame-dependent lowest state.
3. **Two functions `f, g` with `Q f ≈ κ g`, `Q g ≈ κ f`** (same note). Works in principle. Dropped because `H` itself acts on the new functions in closed form, so no charge has to be singled out.
4. **Controlling Gaussian moments by a vector field.** Integrating `div(F X e^(-2G))` with `X` tangent to spheres gives good moment bounds near the valley, but the field vanishes at configurations with three equal singular values, where `G` is of order `|x|³`. The extra region needs its own estimate. Replaced by scaling and the choice of good shells.
5. **Comparing shells by a nonlinear map** `x ↦ x + b x xᵀx`. It is expanding, so no Jacobian is needed, but the same region is a problem. Replaced as in 4.
6. **Direct kernel evaluation of the 256-term seed sum.** `decide` times out; `decide +kernel` on the whole sum runs out of memory; 32 pieces of 8 terms do not finish in 25 minutes and need 7 GB. The cost is not the sum: every lookup decodes a stored text again. **What works** (11 seconds): the terms lie in 8 stored blocks. Write each block once as a list of characters, let Lean check by `rfl` that it is the stored text, and evaluate on the list (`SeedSum`).
