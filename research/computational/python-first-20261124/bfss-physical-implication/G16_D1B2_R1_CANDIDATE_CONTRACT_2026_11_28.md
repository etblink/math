# G16 D1B2 R1 — reviewed bounded candidate

Proceed from strict D1B1 R3 (run 46222508724). Use one index type Fin 4 × Fin 9 for the eight signed singleton terms and 28 triple terms. The actual plane expansion comes from D1B1, the Frobenius delta from D1A, and incidence weights from D0. Finite support uniqueness/cardinality checks are on the 36 labels only; no original gamma table recomputation and no matrix-entry expansion of the Frobenius square.

Target for arbitrary original AlgebraData 2, Boson 2 and color A:
trace ((sum_t Y_t).transpose * sum_t Y_t) = sum_k (if k = 8 then 16/784 else 61/784) * X(k,A)^2.

Proof route: refold the qualified plane expansion as the 36-label sum, apply a generic orthogonal-word Frobenius lemma, interchange finite sums, apply exact incidence weights. Independent consumer instantiates the actual pairedAlgebraData and literal originalHardyY. Keep the G15 half-CAR norm join for the next step; no Hardy or physical promotion. All new named roots require strict native compilation and allowed standard axioms. No prior proof edits, heartbeat changes or linter suppression. Preserve historical RED and GREEN evidence. Manual dispatch only.

Reviewed source donors: D0 a4e71f5d41e505a93e4e7cb70494d4c0a8e774cd; D1A 3956f0a3f62164a0ae1245beb0c0f07e034e60cb; D1B0 c5d12678d7916db42c8c8e009118c57e609002d5; D1B1 c646e44e8bd3a0f403cf929c5f08718bc05619fd; G2 952890f8056c2b115d69a03c08c39762210c1a0b; G15 1a6765a57f4dcea2a1d7f05ac5d37dbbade9bdfc. Use pinned Mathlib matrix sum/trace, finite sum and scalar distribution lemmas. No new numerical experiment.
