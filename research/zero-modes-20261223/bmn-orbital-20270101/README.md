# Combined rotation on the original smooth core

Parent 99da965f61b1ebe6b01efad492eea0451cd66346. Research only.

Orbital constructs the real continuous linear equivalence R(t) on Boson 2.
The two rows transform to cos(t)x_i - sin(t)x_j and sin(t)x_i + cos(t)x_j.
For i < j its inverse is R(-t). Compact support follows by pullback
along the homeomorphism. Composition with the fiber operator gives
a complex linear map U(t)f(x) = sourceSpin(t)(f(R(t)x)) on SmoothCore 2.

The additive law, identity at zero and period 4π hold for every M.
For M.theta = pairedTheta the full turn is pointwise parity24.
A pointwise odd smooth input therefore satisfies U(t+2π)f = -U(t)f.
This result needs no gauge assumption. It does not identify the
physical graph domain or prove the odd-sector estimate there.

ColorRows proves orbital commutation for any common real linear map
on the three color entries of every spatial row. The combined action
preserves pointwise equivariance given this row law and commutation
of the fermion gauge operator with sourceSpin. Specialization to
GaugeData requires proving these hypotheses and passing back to
invariantCore. GaugeCore.boson_eq_gaugeAction identifies the candidate
row action. For the spin part the sum of equal-color bilinears is
invariant under an orthogonal color change. Individual factors need
not be invariant. A proof must transport the full product, for example
by uniqueness of its constant-coefficient differential equation.

Both modules passed strict Lean compilation and leanchecker using
the parent workspace. All seven printed reports list only propext,
Classical.choice and Quot.sound. The two-module replay script was
syntax checked and has not been run separately. The development
probe for support lemma names is excluded from the build.
