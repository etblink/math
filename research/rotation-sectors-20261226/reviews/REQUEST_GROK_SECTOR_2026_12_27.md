Please read critically a set of formal statements in the public repository etblink/math, at commit bddf185feee4f25b34832ba68a3cf61f64778b18. You are the first reader outside the project. The person who suggested part of the route has not read it independently. Look for what is wrong, too broad or unstated. Agreement is not the aim.

Main file (statements with definitions written out):
https://github.com/etblink/math/blob/bddf185feee4f25b34832ba68a3cf61f64778b18/research/rotation-sectors-20261226/lean/SectorStatements.lean

Definitions and proofs behind it, in the same folder: Sector.lean, SectorAlgebra.lean, TopWeight.lean, TopSpan.lean, PairAction.lean, OrbitSpan.lean, OrbitLevel.lean, EvenReference.lean, RotationSector.lean; OddLevel.lean (HW), OddTarget.lean (WeakHW, S).
The generators "rot": https://github.com/etblink/math/blob/bddf185feee4f25b34832ba68a3cf61f64778b18/research/claim-a-20261223/lean/SliceTypeBound.lean
Commutation rules "Rotations": https://github.com/etblink/math/blob/bddf185feee4f25b34832ba68a3cf61f64778b18/research/claim-a-20261223/lean/WeightRestriction.lean
The rotations "actP": https://github.com/etblink/math/blob/bddf185feee4f25b34832ba68a3cf61f64778b18/research/partial-waves-20261226/lean/PartialWaves.lean
Prose version: https://github.com/etblink/math/blob/bddf185feee4f25b34832ba68a3cf61f64778b18/research/rotation-sectors-20261226/RESULT_SECTOR_2026_12_27.md

Setting: the relative SU(2) BFSS matrix-model Hamiltonian H0 on gauge-invariant L2 states, nine space directions numbered 0 to 8. Claim: for every natural number l, the space K_l is the whole isotypic component of type (l,0,0,0); different K_l are orthogonal; the spectrum of H0 on K_l is, as a set, [0, infinity) for even l, and purely discrete and positive for odd l.

Questions:
1. Do the equations in hw_iff (weight l in the plane (8,7); raising equations; annihilation by the generators of axes 0 to 6), with the commutation rules in "Rotations", say exactly that p is a highest-weight vector of type (l,0,0,0) for Spin(9)? Check the sign of the raising equations against the commutation rules. Is a condition missing or superfluous?
2. S2 and S3: do they together define the isotypic component? Is "Like" a correct notion of isomorphic representations? Is K_l possibly smaller or larger than the usual sector for a reason the statements hide, for example because every subspace isomorphic to a finite-dimensional one is finite-dimensional, or because the span is not closed?
3. PairAction.relation and Sector.top_like: does every linear relation between rotated copies of one such vector carry over to another one? Look for a hidden use of a property that only the reference vector has.
4. S6 and S7: do they say what the claim says about H0? Compare the quantifiers with the claim word by word. S6 concerns the spectrum as a set only.
5. RESULT_SECTOR, section "essential spectrum": is each of the three conclusions correct with the stated definition?
6. Do you know a published result that contains or contradicts any of this? Please cite only what you have opened.

For each question answer: correct, wrong, or cannot judge, with the declaration or line that decides it. Say which files you actually opened, and whether you ran Lean. If you did not run it, do not say that the proofs are verified.
