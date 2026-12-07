# FPQ-1F R3 RED — independent consumer scope; R4 repair

Run [47758772583](https://github.com/etblink/math/actions/runs/47758772583), job 146428093151, launch 6b149f17067034f4d2b1fa97b5ed6bdda20248f3, candidate 2b42c364b08c1c0613c50df8123df2fb502d1c43. Artifact [16033660413](https://github.com/etblink/math/actions/runs/47758772583/artifacts/16033660413) downloaded and independently SHA256 verified: 68a150eea622880840d9e2defcd90cea09ef816d8d4874b975e19c8ccf670264. All preflight, exact closure pins, version and controls passed. Native compilation exited 0 (5072 ms), four exact root reports all [propext, Classical.choice, Quot.sound], native olean SHA256 71097d33f1cb3dfa56c5103d47589362221710493452091809126c6c4a4ec774. Separate consumer exited 1 (3082 ms) on the sole diagnostic at line 27:

```
error: automatically included section variable(s) unused in theorem `FPQPolarConsumer.strict_quarter_of_components`:
  [FiniteDimensional ℝ E]
  [CompleteSpace E]
```

Both consumer roots emitted the allowed three-axiom reports. **RED_CONSUMER_LINTER**; native core has clean partial qualification evidence but combined gate remains RED. No mathematical proof changes. R4 moves the two instances from global variable declarations into sylvester_kernel_trivial's local binder, retaining them where needed and removing them from strict_quarter_of_components. This generalizes the latter to arbitrary real inner product domain/codomain, with no weakening of its conclusion. No lint suppression. R3 core blob b3d76aa85c65535d19a7297bd38b923252514126 unchanged; R4 consumer ccc07bfac72a2eeb307c9c6fec762fbed86bf7d3; R4 runner 73408bfee622a7d524efba4d78bd111e4d77191b. Parser controls replayed: 3 positive, 12 negative. R4 repeats all strict checks and requires both zero exits and six root reports, rather than combining receipts across revisions. Main remains unchanged.
