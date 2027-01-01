# Source closure for the literal paired-model gauge square
Pinned branch input: c758e90396143f03d1a607801322b5a0913f9664.
The 230 project modules in closure.json were obtained from the exact
committed sources, each Git blob SHA-1 and source SHA-256 verified against
the source recovery receipt on 7cf3253a (research/source-recovery-claude-20261231).
All 60 direct non-project imports were located in the pinned base. All
230 compiled-module policies are S (strict); no generated source is needed
for this particular cone. The measured.tsv subset was extracted from the
author's measured.tsv (not new timings). It records 0.531 build-job hours,
critical path about 750 s, maximum reported individual peak 5392 MB.

The initial local replay used only -DwarningAsError=true (see
build-local-initial.py and initial-ledger.jsonl). It built three modules,
but their output hashes did not match the author's archive. Its Core
object did match the independently checked focused Core object in the
previous checkpoint. The mismatch is undiagnosed and the initial run
was stopped. No checker ran as part of this 230-module experiment. The
author used -R SRC, -DElab.async=false, -DautoImplicit=false and
-DwarningAsError=true. The revised build.py uses those settings by
default, revalidates source pins and checkpoint dependencies and logs
object digests; it has passed preflight (0 minutes) only. This is not a
completed source replay or a qualified measurement. Full base digests
were not independently verified in this experiment.

Reconstruct the source closure from the pinned repository object (not
from BU or the reviewer's project objects):

    python3 materialize.py /path/to/repo /path/to/new/sources
    python3 build.py --sources /path/to/new/sources --obj /path/to/new/obj \
      --logs /path/to/new/logs --base /path/to/pinned/mathlib \
      --bin /path/to/lean/bin --measured measured.tsv --workers 2 \
      --budget-mb 6500 --minutes 110 --check

Resume with the same paths. The budget is a scheduling estimate using
historical individual peaks, not an enforced OS limit; a single job may
exceed it. A running job can exceed the scheduling window. Stop if the
base has changed, or restart in an empty object/log directory. Inspect
every recorded object mismatch and checker failure. The build's purpose
is to enable checking the existing uncompiled BMNPairedSourceGram draft
at the previous checkpoint; this instantiation has not yet been
compiled or checked. Do not treat these logs as a full FIXED52 replay.
