# Gauge-restricted graph identification conditional on compatible averaging

Parent 2acb26aa1752a0aef0b2672aaa73b29c9de1f476. Builds on the
actual literal deformedCoreCharge identity and NativeClosedGraph.
Five printed theorem roots compiled strictly (lean -j 1
-DwarningAsError=true) and passed stock leanchecker; only the three
standard axioms. Failed initial draft (missing source type annotation
for continuous_fst) retained.

For any closed submodule P of the actual FullL2, restrict the actual
native core to P.comap coreToL2 and close its joint charge graph.
restricted_native_subset and restricted_native_input prove the
unconditional inclusion into the ambient closed graph with input in P.
For a continuous complex-linear average A on FullL2 and a smooth-core
map B, assume A is the identity on P, coreToL2(B f) in P, A agrees with
B through coreToL2, and B commutes with each native deformed charge.
average_maps_restricted and restricted_native_iff then prove exactly

   restricted closed graph = ambient closed graph intersect physical input.

The reverse inclusion uses continuity of the graph average and
single-valuedness of the actual ambient native closed graph. No
assumption of graph norm density is made. At coupling 1 the entire
graph is already identified with the literal upstream deformed family.
This theorem is conditional on averaging compatibility, and its P has
not yet been specialized to genuine GaugeData.physicalSpace. The
earlier UGC4 proves the corresponding massless result using actual
Haar averaging. NativeGaugeConsumer in the parent is an uncompiled
candidate for gauge covariance of the deformed family; establish
commutation with the original Haar average via UGC3's closed graph
integration argument before applying the present theorem.
Rotation-gauge commutation, torus fixedness, distinguished single-spinor
energy and Fourier projection remain separate. No qualification change.

Replay: pinned environment, build after LiteralFullBinding:
    lean -j 1 -DwarningAsError=true -o PhysicalGraph.olean PhysicalGraph.lean
    leanchecker -v PhysicalGraph
