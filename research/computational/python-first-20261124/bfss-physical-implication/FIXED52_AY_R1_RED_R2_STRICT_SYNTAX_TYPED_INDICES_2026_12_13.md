# FIXED52-AY R1 RED — R2 strict syntax and typed color indices

Run [49221445826](https://github.com/etblink/math/actions/runs/49221445826), attempt 1, job 151423776073, candidate dddc2026ca4aa22730b0637ad7cbc87cbc8edb13. Preflight, independent computational audits, pinned dependencies and all four donor compile/replay stages passed. The new native module reports 10 of its 11 intended roots with only propext, Classical.choice and Quot.sound, including the central colorPairedResidual_exchange. However the module compilation failed and no fresh native-module or consumer kernel replay was completed. No AY GREEN qualification claimed.

Exact causal errors:
- lines 52,57,62: unnecessarySeqFocus on the three exchange-bit proofs.
- lines 201,207,231: deprecated if_neg/if_pos.
- lines 244–245: absent OfNat (ColorIndex 2) instances on untyped packedColorPlane arguments. The final root reported sorryAx on recovery; strict rejection retained.

R2 narrow repair: use ordinary sequencing for the three bit proofs, ite_eq_right/ite_eq_left in place of deprecated condition lemmas (spectator02 directly applies the definitional equality), and explicit Fin 3 color literals in both native packed theorem and independent consumer, following the AX-qualified interface. The consumer change anticipates the same typing defect; R1 never reached it. No change to signed permutation, residual algebra, seed data, hypotheses, theorem inventory or strict qualification policy. Native blob 0c36436e7413c248bf974b6cc7b55ec134eba80c; independent consumer blob c15798fabc7be1329ca20215ab4c3bb1247544f9. All prior AX and donor sources unchanged. Exact parent/pin checks updated; 45 pinned files; same six-module compile and fresh replay sequence. No local Lean compilation; R2 awaits manual dispatch.

Evidence artifact [16722148632](https://github.com/etblink/math/actions/runs/49221445826/artifacts/16722148632), 31 files, 878350 bytes, provider SHA256 4c3924651c767c1adc07bd5fc94c9cc82e58fc2027a7c6c00e076dc4e15674e9. Provider log receipt reviewed; archive not independently downloaded this turn.

Required final sentinel BFSS_FIXED52_AY_SIGNED_EXCHANGE_STRICT_GREEN. AX unconditional plane01 result remains qualified. After AY, bind the signed frozen coefficient equality including zero support before claiming unconditional plane02 cancellation. M1 remains open.
