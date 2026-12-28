# Odd-sector spectral counting after SEC1

2026-12-27 (Pacific time). Exploratory branch, evidence A (analytical) and C (bounded computation). Receipt reconciliation of the existing Q result is separate from the new deductions. No Lean run or new gate. Owner's Mathematics Assistant, with the Mathematics Project Lead retaining authority over the canonical proof track.

## Checkpoint 1

SEC1 is GREEN at run [52167894368](https://github.com/etblink/math/actions/runs/52167894368), first attempt. The [authoritative record](https://github.com/etblink/math/blob/4eb9d7387dfa77a58d8b88e71e056ed5c4084677/research/rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md) is on main. The tested revision is 6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e. We independently matched the stored artifact ZIP with the digest recorded in GitHub's run metadata and the job log with the record's SHA-256. The offline check below binds all 168 source and compiled hashes to the embedded pins and rehearsal, 572 root axiom reports, 17 new replay logs and 151 inherited replay records, the four expected control rejections, and the sentinel and module pass events. This is receipt reconciliation. We have not rerun Lean, independently audited every donor or proof, or rechecked the inherited runs.

Read [the common odd-space deduction](COMMON_ODD_SPACE.md) first for the mathematical reuse. It gives a uniform strictly positive lower bound and finite total multiplicity under every energy ceiling across all odd degrees of the specified rotation type. Stronger quantitative estimates will get their own record.

## Replay

In a clone of etblink/math with the checkpoint and the archived main commit available, run from the repository root. If using a shallow clone, fetch the archived main commit first. These commands only read Git objects and write scratch files. The receipt's bytes are already in the authoritative repository, so we do not copy the large archive into this branch.

```sh
set -eu
root=research/triangular-structure-20261227/odd-counting
archive=4eb9d7387dfa77a58d8b88e71e056ed5c4084677
p=research/rotation-sectors-20261226
scratch=$(mktemp -d)
git show "$archive:$p/bfss-sec1-receipt-6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e-1.zip" > "$scratch/receipt.zip"
git show "$archive:$p/sec1_run_52167894368/attempt-1-job-161315837087.log" > "$scratch/job.log"
git show "$archive:$p/sec1_local_receipt.json" > "$scratch/local.json"
(cd "$root" && sha256sum -c SHA256SUMS)
python3 -I "$root/check_sec1.py" "$scratch" > "$scratch/replay.json"
cmp "$root/sec1_check.json" "$scratch/replay.json"
```

Python 3.12.16 in the research environment, standard library only, assertions enabled. Source dependency pins are in [SOURCES.tsv](SOURCES.tsv). Each path is relative to the repository root at the tested commit. Verify the second column with `git rev-parse 6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e:<path>`. The analytical argument has a separate status from the receipt check.

## Handoff

The odd-space result is already stronger than the per-degree quantifiers in the SEC1 headline. Reuse the common form and the existing sector identities. No new valley analysis or proof of compactness is necessary for the deduction. Main, its qualification ledger, workflows and the original triangular atlas are unchanged. The next investigation uses the existing linear-moment and kinetic bounds to get an explicit growth exponent. No claim about zero modes, even-sector spectral type, chaos or a connection to the Fano plane follows.

## Checkpoint 2

[Angular growth](ANGULAR_GROWTH.md) gives the analytical bound \(a_n+C\ge A(n-s)_+^{2/3}\) with universal \(A>0,C,s\ge0\) on the specified odd sectors. Its proof uses the existing common linear moment, kinetic inequality, original rotation formula, finite-dimensional transfer lemma, and existing eigenspace transfer. No new Lean run.

Replay the bounded arithmetic controls (from the repository root):

```sh
python3 -I "$root/check_estimates.py" > "$scratch/estimates.json"
cmp "$root/estimate_check.json" "$scratch/estimates.json"
```

The tests check algebra and rational samples. They neither prove the infinite-dimensional estimates nor establish a new qualification. The next useful issue is the counting rate at fixed odd degree and the three singular values of the configuration matrix.

## Checkpoint 3

[Fixed-degree counting](FIXED_DEGREE_COUNTING.md) contains the proposed Weyl asymptotic, including both bracketing directions, the uniform cell estimate for the far valley, and the exact leading integral. **Analytical proof draft, independent review needed.** The angular dimension \(r_n\) has not yet been computed. See the [dated handoff](HANDOFF_2026_12_27.md) for reuse and remaining obligations.

Replay the finite geometric and grid controls:

```sh
python3 -I "$root/check_counting.py" > "$scratch/counting.json"
cmp "$root/counting_check.json" "$scratch/counting.json"
```

To check every exact Lean source pin in the same clone:

```sh
tested=6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e
while IFS="$(printf '\t')" read -r path blob; do
    test "$(git rev-parse "$tested:$path")" = "$blob"
done < "$root/SOURCES.tsv"
```

The source checks reference blobs at the tested commit, not the branch tip. The journal's scope is the original relative SU(2) model.
