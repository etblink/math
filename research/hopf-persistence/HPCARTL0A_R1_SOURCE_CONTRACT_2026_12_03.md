# ART-L0A R1 — source-exact original plane witness
2026-12-03 Pacific. Status STAGED_UNQUALIFIED. Parent theorem baseline e36c30eec4117fba35c1fb301a2340a15bf2ca31. Work isolated to research/hopf-persistence-conjecture-20261203. Do not merge into main or alter prior qualifications.

## Scope
First bounded subgate of ART-L0; keep full epsilon contraction separate. For v,w on literal Source48Vector with Q(v)=Q(w)=1 and Q(v+w)=2, define W(v,w)=i Γ(v)Γ(w), using actual original Fock normalized all-vector gamma. Polarize the existing original square to obtain anticommutator zero, then prove star W=W and W²=1. These imply norm one on the nonzero original Hilbert carrier analytically. Also prove forward covariance for any v,w under the genuine original G4E gauge unitary and actual S1J real source matrix. This is not gauge invariance of an individual plane operator. Independent consumer selects actual spin block (0,0), colors 0 and 1, proves the three quadratic values, crosswalk to original normalized generator labels, and applies Hermiticity and square. Separate sign reversal root tests one-vector sign flip, not a proof of a particular Weyl group element.

## Source and evidence
New native: lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/HPCARTL0AOriginalPlaneWitness.lean, blob 7790f2deb7ac4e10a2c612bc42d9b76dc20609ef.
New consumer: lean/diagnostics/HPCARTL0AOriginalPlaneWitnessAudit.lean, blob 2b3e6b716c1834184dd4a9b068afa3d9e8da7412.
Direct donor pins:
- SU2BFSSSource48AllVectorFockCliffordSquareProbe.lean 86436ee9a4f3b097bc9cbc4521d5fc582dbd7feb
- SU2BFSSSource48FockGammaSelfAdjointProbe.lean 98889cb8607ccc64091165fbca585acb898b9ddc
- TDC1AOriginalGaugeUnitaryFull48GammaCovariance.lean 5aa97c2b48aadebda7de2f94bd11c084fa15a83e
Other relevant prior source: normalized gamma 7abc03723b3111e4a03389b722054e50d6a9bf30, real-linear gamma a9f446ea7986ca796c2f4b222a5ab710d98590cc, original block label equivalence and square-one geometry. Their transitive tree remains byte-identical to baseline. Prior files with historical staged comments are not newly qualified merely by import. Strict CI must compile and audit actual theorem roots.

Native roots: originalPlane_pair_anticommute; originalPlaneWitness_selfAdjoint; originalPlaneWitness_sq_one; originalPlaneWitness_gauge_forward.
Consumer roots: literal_color_plane_involution; original_plane_sign_reverse.
Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Require cold pinned dependencies, warning-as-error native compilation, separately compiled consumer, permitted axioms only propext/Classical.choice/Quot.sound, exact tested SHA and blobs, artifacts even on red. Local Lean/Lake unavailable. No green claim.

## Subsequent gates
ART-L0B: derive actual three-color plane-vector epsilon covariance from G3A signed cross and determinant-one source theorem; use TDC1A or original axis forward covariance, no new Spin lift. ART-L0C: symmetric spin entries and centered occupation identity (off-diagonal as well as diagonal) via actual CAR; show normalized witness spin quadratic form equals the plane operator for unit real spinor, with source color-plane frame and SO3 gauge transport. ART-L0D: full gauge-invariant bounded multiplication operator adapter on original Hilbert equalizer and principal-singular line; only after finite algebra. No ART dynamical convergence or topological theorem certified by L0A alone. Preserve RED/green receipts.
