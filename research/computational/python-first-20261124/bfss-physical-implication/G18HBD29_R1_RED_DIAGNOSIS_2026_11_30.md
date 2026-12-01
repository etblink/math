# G18HBD29 R1 strict RED diagnosis

November 30, 2026 Pacific. [Run 46597035656](https://github.com/etblink/math/actions/runs/46597035656), [job 142468613923](https://github.com/etblink/math/actions/runs/46597035656/job/142468613923), tested `main` commit `26a13910d4b918d31eefd9f1cf6d5a777067e90a`. **RED_NATIVE.**

Exact checkout, all 324 frozen pins, and pinned Lean and Mathlib restoration passed. Lean reported an application type mismatch at line 89 in `congrArg Prod.fst hu'`. While constructing the Hamiltonian pair equality, Lean expected an equality of Hamiltonian pairs, whose second coordinate is a single Hilbert vector. The available equality `hu'` is of charge-column pairs, whose second coordinate is a function of spin index. Both native axiom reports then included `sorryAx`. The independent consumer and strict axiom checker were skipped.

R2 checks the state equality separately with the first projection on the explicitly typed charge-column pair, then uses the resulting state equality in `Prod.ext`.

| Tested object | Git blob |
| --- | --- |
| Workflow | `bc262c42bd5b5a8e962a85fff09a125629053b6d` |
| Native source | `8b252ad6c070c1347b8c268a7bcf93ccc45bfead` |
| Independent consumer | `8ec15ecbecda438c5767ab0518bb566c45706683` |

[Original job log](G18HBD29_R1_original_job_142468613923.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_a863a9e47f488191836c3ed65953d3e0&account_id=personal). Artifact `15463222763`, 29,877 bytes, SHA-256 `9bdefd0d2497ab617813c61d5d46fae58e709d81505191e616f915ce116ac58d`.
