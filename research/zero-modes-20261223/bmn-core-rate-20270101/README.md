# Pointwise generators on the invariant smooth core

Parent c4ef01b57d21de56b6befb11765c7089a260adf7. Research evidence.

For i < j, the velocity of the orbital argument at zero has rows
-x_j and x_i at i and j respectively. Velocity uses the Frechet chain
rule at each x and the previously proved derivative of the spin product.
CoreRate expresses the result as a complex linear smooth-core operator D

    D = (sum K)/4 + sum_c (position_i,c derivative_j,c - position_j,c derivative_i,c).

The spin sum acts by postcomposition and uses the actual 24 signed pairs.
smooth_velocity_at proves the pointwise derivative at s is D(U(s)f).
Differentiating the pointwise gauge equation of the rotated inputs
and using uniqueness of the derivative gives gauge equivariance of Df.
The L2 kernel characterization then returns Df to the invariant core.
This does not exchange differentiation with an L2 integral.

ModeRate defines angular = i D on the invariant core. For equal orbits
same_rate proves equality of the two angular actions. For a vector
transforming by exp(-i k t), weight proves angular f = k f for real k.
Both are implications. The required orbits and Fourier projectors are
still to be constructed for the application.

Comparison with BMNAngular.rotation_eq and BMNAngularSquare.paperJ
suggests the correct sign. The ordered theta sum in spinPlane should
equal the sum of K because each distinct pair occurs twice with opposite
matrix signs and reversed anticommuting factors, and d = sqrt(2) theta.
A Lean identification with the named paperJ, L2 differentiability,
and finite charge-energy covariance remain open.

All three modules compiled strictly and passed stock leanchecker.
The twelve printed reports use only the standard three axioms.
The parent reduced import environment and objects were reused.
Run bash replay.sh from that workspace with its Lean environment.
The script was syntax checked only. failed.log is a rejected early
attempt using unavailable evaluation lemmas. The accepted proof uses
linear evaluation maps to transport the finite sums.
