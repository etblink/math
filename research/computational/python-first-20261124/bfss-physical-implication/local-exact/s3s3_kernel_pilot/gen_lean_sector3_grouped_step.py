"""Bounded diagnostic for the S3|S3 pilot: step 1 of sector 3 split into one theorem per row group
(`applyZ g_i Y0 = rows_i`, decide +kernel), to test whether kernel memory accumulates within one declaration.
Usage: python3 -I gen_lean_sector3_grouped_step.py OUTDIR (requires the v4 sector-3 module text)."""
import os, sys, pickle
sys.set_int_max_str_digits(0)
out = sys.argv[1]; k = 3
D = pickle.load(open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "s3s3_pilot_sectors.pkl"), "rb"))
P = D["prime"]; S = D["sectors"][k]
src = open(os.path.join(out, "S3S3PilotV4Sector3.lean")).read().split("\n")
base = [l for l in src if not l.startswith("theorem") and not l.startswith("end S3S3")]
# recompute chunks/groups exactly as the generator did
chunks, cur, cur_rows, cur_slots = [], [], 0, 0
for row in S["rows"]:
    slots = [len(row)] + [c + (v << 16) for c, v in row]
    if cur_slots + len(slots) > 64 and cur_rows:
        chunks.append((cur_rows, cur)); cur, cur_rows, cur_slots = [], 0, 0
    cur += slots; cur_rows += 1; cur_slots += len(slots)
if cur_rows: chunks.append((cur_rows, cur))
G = max(1, int(len(chunks) ** 0.5) + 1)
groups = [list(range(i, min(i + G, len(chunks)))) for i in range(0, len(chunks), G)]
y1 = [sum(v * S["s"][cc] for cc, v in row) % P for row in S["rows"]]
L = base[:]; r0 = 0
for gi, g in enumerate(groups):
    nrows = sum(chunks[i][0] for i in g)
    L.append(f"theorem step1_g{gi} : applyZ g{gi} Y0 = [" + ", ".join(str(x) for x in y1[r0:r0 + nrows]) + "] := by decide +kernel")
    r0 += nrows
assert r0 == len(S["rows"])
L.append("end S3S3PilotV4Sector3")
open(os.path.join(out, "Sector3Step1Grouped.lean"), "w").write("\n".join(L) + "\n")
print("groups", len(groups), "rows", r0)
