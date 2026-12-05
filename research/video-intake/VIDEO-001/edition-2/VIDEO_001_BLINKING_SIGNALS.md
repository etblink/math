# VIDEO-001 — The Mathematics of Blinking Signals

**Edition:** 2 — narration-reconciled intake; supersedes the visual-only intake without deleting it.
**Disposition:** source-bound visual and supplied-transcript extraction + independent bounded computational replay; methodological donor candidate, not new Lean qualification or physical evidence.  
**Source:** `math-curve-animation.mp4`, duration 1144.09 s (19:04), 1920×1080.  
**SHA-256:** `1040d5d18082ba1cfdd26d654e0499940285b5c161e57d0658ca830ad0bffd87`.  
**Displayed provenance:** DOI `10.5281/zenodo.24614289`; repository `etblink/math`. DOI/repository correspondence not independently checked in this intake.  
**Method:** inspected 68 sampled frames across the first 17 minutes, 12 targeted closing frames, and the overview sheet. The supplied SRT (463 cues, 00:00:00.280–00:19:03.960) and plain-text transcript were reviewed in full. After removing the transcription-service watermark and normalizing whitespace, their 2,705 words match exactly. They are two presentations of the same transcription, not independent audio verification. Audio was not directly listened to. Timestamps in the original map are approximate visual anchors; the narration supplement gives subtitle anchors. Source video is unchanged. This record distinguishes source content from re-derivation and research interpretation.

## 1. Source map

| Approx. time | On-screen section | Content |
|---|---|---|
| 00:00–01:15 | Introduction / archived repository | Fixed DOI snapshot, definitions, theorems, executable code |
| 01:20–03:25 | What we will build / Blink strings / Counting the survivors / A pattern in the counts | Binary words without consecutive ones; first counts 2, 3, 5, 8; recurrence conjectured |
| 03:30–04:45 | Split by the last bit | Ends in 0 or 01; disjoint exhaustive decomposition |
| 04:50–07:45 | Ordinary generating functions / Factor the denominator / Two geometric series / Check the closed form | Shifted series with coefficients 2,3,5,8; rational function, roots, partial fractions and Fibonacci closed form |
| 07:50–09:30 | The dominant root / The vanishing error / The ratio test / The general principle | Growing and decaying eigenmodes; active roots depend on initial conditions |
| 09:35–11:15 | Two ways to count / Read the seams / A one-to-one match | Independent sets and square-domino tilings; covered seam = 1; open seam = 0 |
| 11:20–12:58 | One step, two entries / The same map, repeated / Double the reach / Count the multiplications | Transfer matrix; powering by squaring; 64 steps vs 6 squarings + 1 application |
| 13:00–14:40 | A sum in one term / Strong induction | Partial-sum identity and induction |
| 14:45–16:12 | Two ways to compute / Where the digits diverge / Relative error / Speed versus precision | Integer recurrence vs binary64 rounded closed form; exact matrix method |
| 16:15–17:40 | A claim you can run / Three independent calculations / A result you can revisit | Illustrative repository tree; 20 checks; deliberate fault at n=12; archive and independent rerun |
| 17:45–19:04 | The chain of reasoning / A reusable template / Archived source | Objects → recurrence → generating function → closed form → growth → algorithm → verified code; re-derive every result |

## 2. Reconstructed mathematical content

Use a(n) for the number of admissible length-n binary words. The video displays a(1)=2, a(2)=3. Extend to the empty word by a(0)=1 (consistent with the matrix seed shown). If the final bit is 0, deletion of that bit leaves any admissible word of length n−1. If it is 1, the previous bit must be 0, so deletion of 01 leaves any admissible word of length n−2. For n≥2 the two cases are disjoint and exhaustive. Thus a(n)=a(n−1)+a(n−2). With Fibonacci F_0=0, F_1=1, a(n)=F_{n+2}.

### Indexing control — confirmed intentional by the narration

The generating function slide begins at x^0 with 2 rather than 1 and displays `(1-x-x²)F(x)=2+x` (approximately 06:07). The closed-form slide subsequently labels the length-n result `a(n)=(φ^(n+2)−ψ^(n+2))/√5`. These are compatible only with the shift made explicit:

- Length-indexed A(x)=Σ_{n≥0}a(n)x^n=(1+x)/(1−x−x²).
- Displayed F(x)=Σ_{n≥0}a(n+1)x^n=(2+x)/(1−x−x²).
- Consequently [x^n]F(x)=a(n+1)=F_{n+3}, whereas [x^n]A(x)=a(n)=F_{n+2}.

The supplied narration explicitly confirms this shift at approximately 07:22–07:31 (SRT cues 181–183): include the empty string and shift the earlier series by one power. Thus A(x)=1+xF(x). This resolves the visual-only intake’s provisional indexing concern; the video correctly distinguishes the conventions. Avoid conflating partial-fraction constants for the shifted and unshifted sequences.

Let φ=(1+√5)/2, ψ=(1−√5)/2. Then 1−x−x²=(1−φx)(1−ψx). The length-indexed coefficients are a(n)=(φ^(n+2)−ψ^(n+2))/√5 = Cφ^n+Dψ^n, with C=φ²/√5, D=−ψ²/√5. Because |ψ|<1, the absolute error from dropping the secondary term is |ψ|^(n+2)/√5 and tends to zero. Hence a(n+1)/a(n)→φ. The general active-root principle applies to nonzero finite-order constant-coefficient recurrence solutions, with limsup exponential rate equal to the maximum magnitude of active characteristic roots; ratio convergence is not automatic for arbitrary recurrences with several dominant modes.

### Exact equivalences

Admissible words of length n correspond to independent vertex sets of the path P_n: bit 1 iff the corresponding vertex is chosen. They also correspond to tilings of n+1 cells with squares and dominoes: each of the n interior seams is marked 1 iff covered by a domino. Two consecutive covered seams would overlap dominoes, so are forbidden. Conversely each admissible word determines a unique tiling by placing dominoes at its marked seams and squares elsewhere. This establishes a bijection, not mere equality of observed counts. Four cells give the five three-bit strings 000,001,010,100,101.

### Transfer matrix and complexity

M=[[1,1],[1,0]], s_0=(2,1)^T, s_k=M^k s_0=(a(k+1),a(k))^T. Its characteristic polynomial is λ²−λ−1. Matrix exponentiation by squaring uses O(log n) matrix multiplication steps; for 64 applications, 6 squarings plus one matrix-vector application suffice. This is an arithmetic-operation count, not O(log n) bit complexity; output size and operand growth matter. Integer recurrence uses O(n) additions. Closed form in fixed binary64 is limited in range and precision; exact algebraic closed form is distinct from its floating-point implementation.

### Partial-sum theorem

For n≥1, Σ_{k=1}^n a(k)=a(n+2)−3. Base case a(1)=2=a(3)−3. From the hypothesis, adding a(n+1) gives a(n+2)+a(n+1)−3=a(n+3)−3. The video labels this strong induction; ordinary induction suffices for this step.

## 3. Computational replay (independent implementation)

Run `python replay.py` with Python 3 standard library only. `replay-output.txt` is the executed result. The script is newly authored from the visual mathematical specification, not retrieved from the referenced repository. It checks brute-force enumeration, integer recurrence, exact algebraic Binet via integer coefficients in Q(√5), and integer matrix exponentiation for n=1..20; explicit seam bijection for n=1..10; the partial-sum identity for n=1..100; and shifted generating-function coefficients through degree 20. These finite tests corroborate, not replace, the general proofs.

The video shows n=32 and n=58 binary64 success; n=85 exact 679891637638612258 versus rounded 679891637638614144. At n=90 exact tail 6346429 versus rounded tail 6369024. The replay uses Cφ^n+Dψ^n and reproduces these displayed values. First mismatch in this implementation is n=69 (one too high), not a universal threshold for every floating-point implementation. A mathematically exact real expression can be numerically unreliable; the 53-bit significand does not alone set the first observed mismatch because intermediate errors also accumulate. Relative error can be small while integer identity fails. Exact recurrence/matrix computations use arbitrary-precision integers.

The video's deliberate matrix corruption at n=12 changes 377 to 378. Our replay injects that same +1 mutation and detects precisely row 12. It is a negative control, not evidence against the underlying combinatorial theorem. The video demonstrates 20 passing comparisons and deliberate rejection of 378; the narration invites a future independent rerun from the archived snapshot. The original tests and archive contents were not inspected here.

## 4. Research abstraction (interpretation, not claims made by the video)

| Donor ID | Method | Potential reuse | Scope ceiling |
|---|---|---|---|
| VID001-M1 | Partition by an exhaustive local incidence constraint | Source-bound finite occupation patterns and selection rules | Does not establish physical selection |
| VID001-M2 | Explicit bijection, including inverse and indexing | Clifford/Fock, Hopf and source adapters | Shared counts alone never establish equivalence |
| VID001-M3 | Active-mode spectral analysis and initial-condition checks | Distinguish allowed modes from actually excited/selected modes; asymptotic models | Finite transfer matrix is not BFSS Hamiltonian dynamics |
| VID001-M4 | Exact computation vs numerical approximation | Fixed-trial certificates and exact arithmetic controls | Finite checks are not continuum theorems |
| VID001-M5 | Independent representations + deliberate mutants | Strict-gate consumers and validator reliability | Passing a mutant test detects that fault class only |
| VID001-M6 | Claim → code → test → DOI snapshot → independent replay | Evidence provenance and reproducibility | Archive existence alone is not qualification |

Additional transferable insight: the same local adjacency rule yields different global counts on a path and on a cycle. For a cycle of n≥3 vertices, partition on whether a fixed vertex is chosen to obtain a(n−1)+a(n−3), e.g. n=4 gives 7 versus path count 8. This is a new illustrative countercontrol, not shown in the video: relational admissibility depends on global incidence and boundary conditions. It prevents overpromoting a local constraint to a unique global geometry. The IBI connection is illustrative, not proof of IBI or a preferred physical ontology. Golden-ratio emergence here is generic mathematics; no special evidence for BFSS, NFC or HoE. The active-root idea is likewise a method donor, not a bridge between finite matrices and the closed physical Hamiltonian.

## 5. Preservation and intake status

Keep source identity, source-derived statements, derivations, indexing note, executable replay, output and cross-track donor table together. Future videos can use sequential intake IDs and the same evidence distinctions. No changes to either GitHub repository, no CI launch, no claim of new formal qualification. This record is ready for review before any repository ingestion. The supplied transcript is reviewed and preserved; direct audio fidelity, original DOI artifact and exact original test/code paths remain unverified. A DOI resolver request did not return an accessible page during this review; no conclusion about archive availability follows. No repository writes. See NARRATION_AUDIT.md for the added source-grounded findings and scope controls.
