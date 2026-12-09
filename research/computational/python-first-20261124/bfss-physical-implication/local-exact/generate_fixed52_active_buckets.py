#!/usr/bin/env python3
"""Deterministic source-bound Lean certificate generator; Python is not a proof oracle.

Every emitted source chunk, row and cancellation is kernel checked.  The
generator accepts any finite selection of the 8 x 256 active phase-buckets.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

BASE = "OAI/MathematicalPhysics/BFSS/Contrib/Kotler"
MOD = BASE.replace("/", ".")
FOLDER = "Fixed52Generated"
NS = "FCP.BFSSFixed52.Generated"
SEED_PIN = "ea83d318f36e1a2f169169dffc7b5a6efcebda46"
GAMMA_PIN = "b9b8192055c70f0d001d7982669b9823c55562ed"
IMAG = {0, 1, 5, 6}


def gitblob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_data(repo):
    seed = (repo / "lean" / BASE / "BFSSFixed52SeedData.lean").read_bytes()
    gamma = (repo / "lean" / BASE / "SU2RealGammaProbe.lean").read_bytes()
    assert gitblob(seed) == SEED_PIN and gitblob(gamma) == GAMMA_PIN
    strings = re.findall(r'"([0-9a-f]*)"', seed.decode())
    assert len(strings) == 256
    blocks = []
    for b, raw in enumerate(strings):
        assert len(raw) % 6 == 0
        rs = [(65536*b+int(raw[k:k+4], 16), int(raw[k+4:k+6], 16)-128)
              for k in range(0, len(raw), 6)]
        assert rs and all(z != 0 for _, z in rs)
        assert all(x[0] < y[0] for x, y in zip(rs, rs[1:]))
        blocks.append(rs)
    assert sum(map(len, blocks)) == 19136
    assert max(map(len, blocks)) == 130
    assert sum(z*z for rs in blocks for _, z in rs) == 8072064
    g = gamma.decode()
    def table(a, b):
        s = g[g.index(a):g.index(b)]
        rows = re.findall(r"\| (\d+) => !\[([^\]]+)\]", s)
        assert [int(i) for i, _ in rows] == list(range(9))
        return [[int(x) for x in row.split(",")] for _, row in rows]
    perm = table("private def perm", "private def sign")
    sign = table("private def sign", "private def gammaInt")
    assert all(sorted(r) == list(range(16)) for r in perm)
    assert all(len(r) == 16 and set(r) <= {-1, 1} for r in sign)
    return strings, blocks, perm, sign


def row_specs(i, b, perm, sign):
    for j in range(24):
        for e in range(2):
            a, c = 2*(j//3)+e, j%3
            s = perm[i][a]
            k, f = 3*(s//2)+c, s%2
            ph = e+f
            assert (ph == 1) == (i in IMAG)
            phase = 1 if ph < 2 else -1
            w = sign[i][a]*sign[8][s]*phase
            src = b ^ (((1 << j) ^ (1 << k)) >> 16)
            yield j, e, k, f, w, src


def row_records(spec, blocks):
    j, e, k, f, w, b = spec
    for n, z in blocks[b]:
        mid = n ^ (1 << k)
        dest = mid ^ (1 << j)
        parity = ((n & ((1 << (k+f))-1)).bit_count()
                  + (mid & ((1 << (j+e))-1)).bit_count()) % 2
        yield dest, z*w*(-1 if parity else 1)


def replay(i, b, blocks, perm, sign):
    rows = []
    sums = {}
    for spec in row_specs(i, b, perm, sign):
        rs = list(row_records(spec, blocks))
        for m, z in rs:
            assert m >> 16 == b
            sums[m] = sums.get(m, 0) + z
        rows.append((spec, rs))
    assert len(rows) == 48 and all(z == 0 for z in sums.values())
    return rows, len(sums)


def literal(rs):
    return "[\n" + ",\n".join(
        "  " + ", ".join(f"({m}, {z})" for m,z in rs[k:k+5])
        for k in range(0, len(rs), 5)) + "\n]"


def header(imports, ns):
    return "".join(f"import {m}\n" for m in imports) + f"""
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace {ns}
open FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

"""


def source_module(b, strings, blocks):
    ns = NS
    s = header([MOD+".BFSSFixed52ChunkDecoder"], ns)
    raw, rs = strings[b], blocks[b]
    chunks = [rs[k:k+10] for k in range(0, len(rs), 10)]
    for j, chunk in enumerate(chunks):
        n = f"s{b}_{j}"
        s += f"""def {n}raw : String := "{raw[60*j:60*(j+1)]}"
def {n}records : List OccupationRecord := {literal(chunk)}

theorem {n}eq : decodedGlobal {b} {n}raw = {n}records := by
  decide +kernel

#print axioms {n}eq

"""
    for j in reversed(range(len(chunks))):
        n, nn = f"s{b}_{j}", f"s{b}_{j+1}"
        last = j == len(chunks)-1
        rt = n+"raw" + ("" if last else f" ++ {nn}rawTail")
        ct = n+"records" + ("" if last else f" ++ {nn}recordTail")
        proof = n+"eq" if last else f"""by
  exact (decodedGlobal_append {b} {n}raw {nn}rawTail (by decide +kernel)).trans
    (congrArg₂ List.append {n}eq {nn}tail_eq)"""
        s += f"""def {n}rawTail : String := {rt}
def {n}recordTail : List OccupationRecord := {ct}

theorem {n}tail_eq : decodedGlobal {b} {n}rawTail = {n}recordTail := {proof}

#print axioms {n}tail_eq

"""
    n = f"s{b}_0"
    s += f"""theorem source{b}_raw : (seedBlocks[{b}]?.getD "") = {n}rawTail := by
  decide +kernel

#print axioms source{b}_raw

def source{b} : List OccupationRecord := {n}recordTail

theorem source{b}_eq : globalBlockRecords {b} = source{b} :=
  (decodedGlobal_source {b}).trans
    ((congrArg (decodedGlobal {b}) source{b}_raw).trans {n}tail_eq)

#print axioms source{b}_eq

end {ns}
"""
    return s


def row_name(j, e):
    return f"row{2*j+e:02d}"


def tag(i, b):
    return f"P{i}B{b:03d}"


def row_module(i, b, rows):
    ns = NS+"."+tag(i,b)
    phase = "phaseImag" if i in IMAG else "phaseReal"
    s = header([f"{MOD}.{FOLDER}.Source{src:03d}"
                for src in sorted({spec[-1] for spec, _ in rows})], ns)
    for spec, rs in rows:
        j,e,_,_,_,src = spec
        n = row_name(j,e)
        s += f"""def {n} : List (ℕ × ℤ) := {literal(rs)}

theorem {n}_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket {i} ({j},{e}) {b})) {i} ({j},{e})
      ({phase} (residualPhase {i} ({j},{e}))) = {n} := by
  have hs : sourceBucket {i} ({j},{e}) {b} = {src} := by decide +kernel
  rw [hs, {NS}.source{src}_eq]
  decide +kernel

#print axioms {n}_eq

"""
    return s+f"end {ns}\n"


def aggregate_module(i,b):
    t = tag(i,b)
    ns = NS+"."+t
    phase = "phaseImag" if i in IMAG else "phaseReal"
    s = header([f"{MOD}.{FOLDER}.{t}Rows{k}" for k in range(6)],ns)
    s += "def rowTable : Fin 24 → Fin 2 → List (ℕ × ℤ) :=\n  ![\n"
    s += ",\n".join(f"    ![{row_name(j,0)}, {row_name(j,1)}]" for j in range(24))
    s += f"""
  ]

theorem rowTable_source (j : Fin 24) (e : Fin 2) :
    rowPhaseRecords (globalBlockRecords (sourceBucket {i} (j,e) {b})) {i} (j,e)
      ({phase} (residualPhase {i} (j,e))) = rowTable j e := by
  fin_cases j <;> fin_cases e
"""
    s += "".join(f"  · exact {row_name(j,e)}_eq\n" for j in range(24) for e in range(2))
    s += f"""
#print axioms rowTable_source

def literalRows : List (ℕ × ℤ) :=
  (List.finRange 24).flatMap fun j =>
    (List.finRange 2).flatMap fun e => rowTable j e

theorem bucket_source : bucketPhaseRecords {b} {i} {phase} = literalRows := by
  unfold bucketPhaseRecords literalRows
  simp only [rowTable_source]

#print axioms bucket_source

end {ns}
"""
    return s


def audit_module(i,b):
    t = tag(i,b)
    ns = NS+"."+t
    audit_ns = "FCP.BFSSFixed52Independent.Generated."+t
    phase = "phaseImag" if i in IMAG else "phaseReal"
    s = header([f"{MOD}.{FOLDER}.{t}All",
                "diagnostics.BFSSFixed52Bucket0Imag0Audit"],audit_ns)
    s += f"""theorem literal_zero :
    SparseAccumulator.sortedZero {ns}.literalRows = true := by
  decide +kernel

#print axioms literal_zero

theorem source_zero : bucketSortedZero {b} {i} {phase} = true := by
  unfold bucketSortedZero
  rw [{ns}.bucket_source]
  exact literal_zero

#print axioms source_zero

theorem active_zero : bucketSortedZero {b} {i} (activePhase {i}) = true :=
  source_zero

#print axioms active_zero

end {audit_ns}
"""
    return s


def generate(repo, out, pairs):
    strings, blocks, perm, sign = source_data(repo)
    out.mkdir(parents=True, exist_ok=False)
    modules, coverage, used = [], [], set()
    data = {}
    for i,b in pairs:
        rows, keys = replay(i,b,blocks,perm,sign)
        data[i,b] = rows
        used.update(spec[-1] for spec,_ in rows)
        coverage.append({"plane":i,"bucket":b,"phase":"imag" if i in IMAG else "real",
                         "contributions":sum(len(rs) for _,rs in rows),"keys":keys})
    def emit(path, ns, s):
        dst = out/path
        dst.parent.mkdir(parents=True,exist_ok=True)
        raw = s.encode("utf-8")
        dst.write_bytes(raw)
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
        roots = re.findall(r"(?m)^#print axioms (\S+)$",s)
        modules.append({"path":path,"sha256":hashlib.sha256(raw).hexdigest(),
                        "roots":[ns+"."+n for n in roots]})
    for b in sorted(used):
        emit(f"{BASE}/{FOLDER}/Source{b:03d}.lean",NS,source_module(b,strings,blocks))
    for i,b in pairs:
        t = tag(i,b)
        for k in range(6):
            emit(f"{BASE}/{FOLDER}/{t}Rows{k}.lean",NS+"."+t,row_module(i,b,data[i,b][8*k:8*k+8]))
        emit(f"{BASE}/{FOLDER}/{t}All.lean",NS+"."+t,aggregate_module(i,b))
        emit(f"diagnostics/{FOLDER}/{t}Audit.lean","FCP.BFSSFixed52Independent.Generated."+t,audit_module(i,b))
    manifest = {"seed":SEED_PIN,"gamma":GAMMA_PIN,"coverage":coverage,"source_blocks":sorted(used),
                "modules":modules}
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(f"Generated {len(modules)} modules, {sum(len(m['roots']) for m in modules)} roots, {len(pairs)} active buckets")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,default=Path("."))
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--pairs",nargs="+",required=True,help="plane:bucket, or all")
    a = p.parse_args()
    if a.pairs == ["all"]:
        pairs = [(i,b) for i in range(8) for b in range(256)]
    else:
        pairs = [tuple(map(int,x.split(":"))) for x in a.pairs]
        assert all(len(x)==2 and 0<=x[0]<8 and 0<=x[1]<256 for x in pairs)
        assert len(pairs)==len(set(pairs))
        pairs.sort()
    generate(a.repo,a.output,pairs)


if __name__ == "__main__":
    main()
