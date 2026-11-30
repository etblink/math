# G18HBD20 paired plane action on the original Hilbert space

November 30, 2026 Pacific. Baseline `bfd51467795d165b2d22caf3754a1160e42a09f0`. **STAGED_UNTESTED.** The [G18HBD19 qualification](G18HBD19_R1_GREEN_QUALIFIED_2026_11_30.md) supplies full charge covariance on the smooth core.

This candidate proves that the original plane action preserves the `coreToL2` inner product. It uses fiber isometry, volume preservation of the orbital isometry, and the existing integral formula for the core pairing. The norm identity extends the original action and its inverse along the dense `coreToL2` embedding. The independent consumer checks both almost-everywhere formulas on embedded core inputs. Graph invariance is the subsequent step, using this action with G18HBD19.

The library adapters were checked against the pinned Mathlib source. [Volume preservation](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean) · [Dense isometric extension](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Normed/Operator/Extend.lean).

Candidate source blob `427a67d3b6292a2f360fc7f6c9964fa75111e209` and consumer blob `3af87a9d69e820b27dadc943dd474bc7a2cb5e68`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd20-paired-plane-l2-action-strict.yml) checks the exact main SHA, 154 frozen pins, the three-entry blob manifest, native source, independent consumer and five named axiom reports.
