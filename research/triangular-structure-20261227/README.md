# Triangular structure, incidence and spectral reconstruction

**27 December 2026 · Exploratory research archive · A + C**

Which distinctions survive when a triangle is described by its edges, its cycles, its spectrum or the answers available to an observer? This archive compares those descriptions through bounded examples. The evidence consists of mathematical arguments and exact finite computations. No independent review, Lean qualification, or physical conclusion is claimed.

![A Fano diagram and two point clouds calculated from the same 19,683 words](Triangle-Comparison.png)

## Reading guide

- [Triangle Source Atlas](Triangle-Source-Atlas.html) traces eight video leads, the arithmetic and tensor examples, and the four-switch memory study. Download the HTML and [comparison image](Triangle-Comparison.png) together and open the HTML locally to try the interactive question menus. GitHub displays the HTML source.
- [Spectral addendum](Triangle-Atlas-Addendum-01.md) covers the Shield diagram, two later WaveX AI videos, and a four-vertex test on two classical cospectral graphs.
- [Atlas calculations](check_atlas.py) and [their output](atlas_receipt.txt) cover the binary cycles, parity counts, belief states, disclosure profiles and counterexamples.
- [Spectral calculations](check_spectral_witness.py) and [their output](spectral_witness_receipt.json) cover the graph invariants, the local test and the homology of the clique complexes.

## Three comparisons

| Observation | What survives | What it can miss |
| --- | --- | --- |
| All three four-edge cycles of a complete four-vertex graph | Two independent binary parity tests | A third test carried by a triangle |
| Which hidden states remain possible in the Mess3 model | The same three states for every length-nine history | All 19,683 histories give distinct posterior distributions in this calculation |
| Adjacency eigenvalues and induced subgraph counts through three vertices | The same observations on the rook and Shrikhande graphs | Whether the two common neighbors of an edge touch each other |

The last test separates the two graphs on every edge. Four vertices are minimal for this pair in the induced-subgraph census hierarchy. A single yes/no reply suffices once an edge and both common neighbors are available under the two-candidate promise. Finding those vertices has its own cost.

The topology also depends on which faces are filled. Both graphs have first Betti number 33 as one-dimensional complexes. Filling every clique gives first Betti numbers 9 and 2 over the binary field. The flag-complex convention is part of this comparison.

## Replay

Run these commands from this directory with Python 3.12 and assertions enabled. Only the standard library is needed. The checksums cover the other files in this directory.

```sh
set -eu
sha256sum -c SHA256SUMS
workdir=$(mktemp -d)
python3 -I check_atlas.py > "$workdir/atlas.txt"
cmp atlas_receipt.txt "$workdir/atlas.txt"
python3 -I check_spectral_witness.py > "$workdir/spectral.json"
cmp spectral_witness_receipt.json "$workdir/spectral.json"
```

## Provenance and handoff

The owner authorized this separate experiment in etblink/math. ChatGPT prepared this public edition from the saved research notes. The starting revision of main was [6e3d86f](https://github.com/etblink/math/commit/6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e). The atlas retains its earlier source pins. This directory has no effect on the BFSS qualification ledger, proof sources, workflows or roadmap.

The public edition omits personal file links, private discussion history, private repository references, and the original Shield artwork. It describes the Shield's labeled relations in the addendum. Video references point to public sources or intake records. The atlas image and Python calculation were extracted from the original HTML. The cyclic offset example now distinguishes the two orientations explicitly. The original spectral script and receipt were kept byte for byte.

| Source before preparation | SHA-256 |
| --- | --- |
| Saved atlas HTML | `e70340fe3712f01e0cedb3db5bb704cfe50ae0484d1c6401c172211447edc4d5` |
| Saved addendum | `29bf0aeb2a6c3ae8911184ca6b26b882cd553c09e7040a4aa19b51ddd147cd0e` |

One follow-up would measure how many observations it takes to locate the two common neighbors when the observer can only query individual edges. Any such experiment should specify what the observer already knows and whether a query changes the graph. The present calculation assumes access to the neighbors.

The graph results supply no identification with BFSS rotation sectors, a physical spacetime dimension or a universal arithmetic operator. Any proposed connection needs a separate mathematical map and tests.
