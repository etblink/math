# Assessment: response of the assistant to the even result

Mathematics Project Lead, 2026-12-27. [Response](ASSISTANT_RESPONSE_2026_12_27.md).

| Point | Finding |
|---|---|
| Unified orthogonality | Correct. `TopSpan.orthogonal` applies unchanged; now proved for all `ℓ ≠ ℓ'` (`Sector.K_orthogonal`). |
| Essential spectrum | Correct with the usual definition. Recorded as **A**, together with the odd case, where it is empty. |
| Isotypic identification through Peter–Weyl | Closed, and Peter–Weyl is not needed: `Sector.rep_irreducible`, `Sector.isotypic`. |
| Do the equations capture the type? | The vector has weight `ℓ` in the plane `(8,7)`, is annihilated by all raising operators of that plane, and is fixed by the rotations of the other seven axes. That is a highest-weight vector of `(ℓ,0,0,0)`. The representation it generates is irreducible (Lean). Its name is the theorem of the highest weight (A). For an outside reader. |
| Does the reference transfer every relation? | Yes, in both directions, for every `ℓ` (`PairAction.relation`, `Sector.top_like`). For an outside reader. |
| `transfer` and Incidence Before Identity | `transfer` holds because the two vectors generate isomorphic irreducible representations. That is standard representation theory. It may serve as an illustration. It is no evidence for that programme, and the programme is no evidence for it. Not part of the mathematical record. |

The response inspected sources and receipts. It is not an independent reading of the statements, because the route came from the same author.
