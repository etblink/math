Please read critically two new texts in the public repository etblink/math, at commit 5907540012344954563487e20aa47ee8f444d798. Both were written after, and because of, your reading of the statements M1 to M5 at commit 491137a1c444699abb4c46a3188efe59e755c512. Nobody else has read them. Look for what is wrong, too broad or unstated. Agreement is not the aim.

Part 1. Formal statements, D1 to D9
Statements: https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/multiplets-20261227/lean/PartStatements.lean
The new abstract theorem behind D2 and D4: https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/multiplets-20261227/lean/PartSpectrum.lean
The claim they are meant to state (section F1, table and title): https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/multiplets-20261227/CONTRACT_PROPOSAL_DPO1_2026_12_28.md
Definitions they use:
part, Commutes, fixed, spectrumSet: https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/invariant-spectrum-20261225/supplement/ReducedSpectrum.lean
DiscretePart, Reduces, Stable: https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/claim-a-20261223/lean/ChargeClosure.lean
eigenspace: https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/colour-cell-20261223/lean/ClosedMultiplet.lean
spectrum of a closed span of eigenvectors: https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/rotation-sectors-20261226/lean/EigenSplit.lean
K n, the sector (n,0,0,0): https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/rotation-sectors-20261226/lean/Sector.lean

Part 2. An analytical argument, not in Lean
https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md
How your earlier points were handled: https://github.com/etblink/math/blob/5907540012344954563487e20aa47ee8f444d798/research/multiplets-20261227/reviews/ASSESSMENT_GROK_MULTIPLETS_2026_12_28.md

Questions on part 1:
1. Do D1 to D9 together say what the title and the table in F1 say, word by word? Name every part of the title that no statement carries.
2. D2 and D4 say that some P with IsProj P W and some hc exist. Does this fix the operator, so that "the part of H in K+" is well defined? Is "spectrum" the usual spectrum of an unbounded operator?
3. inside and outside in PartSpectrum: are the hypotheses enough, and is any of them hidden? In outside, does the step from the resolvent of H to the resolvent of the part hold?
4. Do heavy_iff and odd_iff describe the right functions? Six asks for six different axes. Is that now enough for the words "types with lambda_2 + lambda_3 >= 3"?
5. D7 and D8: are the constants chosen before n? Does D9 show that they are not empty?

Questions on part 2:
6. Section 1: does the passage from the closed charges to bounded Clifford generators on the whole positive-energy space hold, including domains? Is the rotation part (U_S, V, and the passage of covariance from core functions to closed charges) complete?
7. Section 2: is the closure of the heavy core functions really the whole sum of the heavy rotation types, and the same for odd types?
8. Section 3: check (a), (b), (c) for every l and every R, including half-integer weights and l = 0, 1.
9. Sections 4 and 5: are both inclusions of the theorem proved? Is the argument for the spectrum on R = (2,0,0,0) complete?

For each question answer: correct, wrong, or cannot judge, with the line or declaration that decides it. Say which files you actually opened, and whether you ran Lean. If you did not run it, do not say that the proofs are verified.
