# Research video intake — consolidated collection

Date: 2026-12-04 Pacific. Owner-authorized preservation on canonical `main`. Status: **RESEARCH_INTAKE_ONLY / bounded analytical and local computational evidence**, not a native qualification, new empirical result, validation of BFSS or HoE, or active-roadmap change.

## Reading order

| ID | Preferred edition | Preserved earlier edition | Theme |
|---|---|---|---|
| VIDEO-001 | [Edition 2](VIDEO-001/edition-2/VIDEO_001_BLINKING_SIGNALS.md) · [narration audit](VIDEO-001/edition-2/NARRATION_AUDIT.md) | [Edition 1](VIDEO-001/edition-1/VIDEO_001_BLINKING_SIGNALS.md) | Constraints, recurrence, exact verification |
| VIDEO-002 | [Edition 1](VIDEO-002/edition-1/VIDEO_002_INCIDENCE_BEFORE_IDENTITY.md) | — | Incidence, identity, symmetry and countermodels |
| VIDEO-003 | [Edition 2](VIDEO-003/edition-2/VIDEO_003_RELATIONAL_HOPFION.md) · [narration audit and forward research](VIDEO-003/edition-2/NARRATION_AUDIT_AND_FORWARD_RESEARCH.md) | [Edition 1](VIDEO-003/edition-1/VIDEO_003_RELATIONAL_HOPFION.md) | Chain complexes, coupling, Hopf charge and persistence |
| VIDEO-004 | [Edition 1](VIDEO-004/edition-1/VIDEO_004_BFSS_MATRIX_MODEL.md) | — | BFSS dynamics, thermal correspondence and regulator controls |

[Cross-video synthesis and research obligations](CROSS_VIDEO_SYNTHESIS.md) · [machine-readable provenance and byte pins](ARCHIVE_MANIFEST.json).

The historical memoranda, source text, manifests, code and output are preserved without silently rewriting their original off-repository disposition or original notation. VIDEO-001 and VIDEO-003 edition 1 are historical; edition 2 resolves the indexing/narration questions. Transcripts are supplied transcriptions, not independent audio-fidelity evidence. VIDEO-003 edition 2 has the full minute-marked transcript; the original SRT/TXT remain truncated. VIDEO-004's generic simulation repository has not been source-identified. The VIDEO-001 displayed DOI has not been independently bound to the working repo.

## Local replay

From this directory, use Python 3 with SymPy and NumPy (original recorded environment Python 3.13.5, SymPy 1.14.0, NumPy 2.3.5). Execute the five distinct replay scripts from their preferred editions and compare stdout to the adjacent saved output. All five exited zero and reproduced their saved stdout byte-for-byte during consolidation. Duplicate historical edition paths reuse identical Git blob objects.

```sh
python VIDEO-001/edition-2/replay.py
python VIDEO-002/edition-1/replay.py
python VIDEO-003/edition-2/replay.py
python VIDEO-003/edition-2/replay-v2.py
python VIDEO-004/edition-1/replay.py
```

The checks concern elementary models, exact finite algebra, and synthetic controls. They do not re-execute the original physical BFSS source or qualify new Lean declarations. The initial VIDEO-004 syntax failure remains recorded in its manifest.

## Preservation boundary

The six original ZIPs passed ZIP integrity and every internal SHA-256 check. A separate downloadable bundle contains the six untouched original archives, including the VIDEO-003 and VIDEO-004 sampled visual evidence. At this text consolidation checkpoint the binary ZIP payloads and original MP4s are not committed; their exact hashes and sizes are recorded in the archive manifest. Preserve the bundle independently or attach it as supplementary evidence. The MP4s (about 620 MB total) should remain outside normal Git history; their SHA-256 identities are recorded. No claim that source audio fidelity was independently verified.

Read under the [truth-first charter](../methodology/TRUTH_FIRST_FOUNDATIONAL_RESEARCH_CHARTER_2026_11_18.md) and [scoped release](../maintenance/MAINTENANCE_EXIT_SCOPED_RELEASE_2026_11_28.md). The collection is discoverable research-donor material, separate from the qualified theorem atlas and active physical existence roadmap.
