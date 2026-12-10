#!/usr/bin/env python3
"""Generate exact finite block-order certificates; no Python assertion is a Lean premise."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from generate_fixed52_active_buckets import source_data, BASE, MOD

NS="FCP.BFSSFixed52Independent.BlockChecks"
FOLDER="Fixed52BlockChecks"
N=256
SIZE=8


def header(imports,ns):
    return [*(f"import {m}" for m in imports),"",
            "set_option autoImplicit false","set_option warningAsError true",
            "set_option maxRecDepth 4096","",f"namespace {ns}",
            "open OAI.BFSSQuantum FCP.BFSSFixed52",""]


def block_lines(b,raw):
    # Every boundary is checked in Lean by checkBlockTo; the literal text
    # is independently tied to the actual frozen seedBlocks entry.
    assert raw and len(raw)%6==0
    chunks=[raw[k:k+60] for k in range(0,len(raw),60)]
    keys=[0]+[int(c[-6:-2],16)+1 for c in chunks]
    assert keys==sorted(set(keys))
    tag=f"b{b:03d}"
    lines=[]
    for j,c in enumerate(chunks):
        lines += [f'private theorem {tag}_chunk{j} :',
                  f'    checkBlockTo {keys[j]} {keys[j+1]} "{c}".toList = true := by',
                  '  decide +kernel','']
    def suffix(j):
        return ' ++ '.join([*(f'"{c}"' for c in chunks[j:]),'""'])
    n=len(chunks)
    lines += [f'private theorem {tag}_tail{n} :',
              f'    checkBlockFrom {keys[n]} "".toList = true := rfl','']
    for j in reversed(range(n)):
        lines += [f'private theorem {tag}_tail{j} :',
                  f'    checkBlockFrom {keys[j]} ({suffix(j)}).toList = true :=',
                  f'  checkBlockTo_string_append {keys[j]} {keys[j+1]} "{chunks[j]}"',
                  f'    ({suffix(j+1)}) {tag}_chunk{j} {tag}_tail{j+1}','']
    lines += [f'private theorem {tag}_text :',
              f'    (seedBlocks[{b}]?.getD "") = {suffix(0)} := by',
              '  decide +kernel','',
              f'theorem block{b:03d}_checked : blockCheck {b} = true :=',
              f'  checked_of_text {b} _ {tag}_text {tag}_tail0',
              f'#print axioms block{b:03d}_checked','']
    return lines


def case_tree(lo,hi,indent,leaf):
    if hi-lo==1:
        return leaf(lo,indent)
    mid=(lo+hi)//2
    return [f"{indent}by_cases h{lo}_{hi} : b < {mid}",
            *prefix_case(case_tree(lo,mid,indent+"  ",leaf),indent),
            *prefix_case(case_tree(mid,hi,indent+"  ",leaf),indent)]


def prefix_case(lines,indent):
    assert lines[0].startswith(indent+"  ")
    return [indent+"· "+lines[0][len(indent)+2:],*lines[1:]]


def generate(repo,out):
    strings,blocks,_,_=source_data(repo)
    assert len(strings)==len(blocks)==N
    out.mkdir(parents=True,exist_ok=False)
    modules=[]
    def emit(path,ns,lines):
        raw=("\n".join(lines)+"\n").encode()
        assert not re.search(rb"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",raw)
        dest=out/path
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(raw)
        roots=[ns+"."+m for m in re.findall(r"(?m)^#print axioms (\S+)$",raw.decode())]
        modules.append({"path":path,"sha256":hashlib.sha256(raw).hexdigest(),"roots":roots})
    for lo in range(0,N,SIZE):
        hi=lo+SIZE
        ns=f"{NS}.G{lo:03d}"
        lines=header([MOD+".BFSSFixed52BlockCheck"],ns)
        lines += ['private theorem checked_of_text (b : ℕ) (s : String)',
                  '    (he : (seedBlocks[b]?.getD "") = s)',
                  '    (hc : checkBlockFrom 0 s.toList = true) : blockCheck b = true := by',
                  '  unfold blockCheck', '  rw [he]', '  exact hc', '']
        for b in range(lo,hi):
            lines+=block_lines(b,strings[b])
        lines += [f"theorem range_checked (b : ℕ) (hlo : {lo} ≤ b) (hhi : b < {hi}) :",
                  "    blockCheck b = true := by"]
        def leaf(k,indent):
            return [f"{indent}have hb : b = {k} := by omega",
                    f"{indent}exact (congrArg blockCheck hb).trans block{k:03d}_checked"]
        lines += case_tree(lo,hi,"  ",leaf)
        lines += ["#print axioms range_checked","",f"end {ns}"]
        emit(f"diagnostics/{FOLDER}/G{lo:03d}.lean",ns,lines)
    imports=[f"diagnostics.{FOLDER}.G{k:03d}" for k in range(0,N,SIZE)]
    lines=header(imports,NS)
    lines += ["theorem all_blocks_checked_nat (b : ℕ) (hhi : b < 256) :",
              "    blockCheck b = true := by"]
    def group_leaf(k,indent):
        lo=k*SIZE
        # The case tree compares Nat bucket indices, not group indices.
        return [f"{indent}exact G{lo:03d}.range_checked b (by omega) (by omega)"]
    def group_tree(lo,hi,indent):
        if hi-lo==1:
            return group_leaf(lo,indent)
        mid=(lo+hi)//2
        return [f"{indent}by_cases h{lo}_{hi} : b < {mid*SIZE}",
                *prefix_case(group_tree(lo,mid,indent+"  "),indent),
                *prefix_case(group_tree(mid,hi,indent+"  "),indent)]
    lines += group_tree(0,N//SIZE,"  ")
    lines += ["#print axioms all_blocks_checked_nat","",
              "theorem all_blocks_checked (b : Fin 256) : blockCheck b.val = true :=",
              "  all_blocks_checked_nat b.val b.isLt",
              "#print axioms all_blocks_checked","",f"end {NS}"]
    emit(f"diagnostics/{FOLDER}/All.lean",NS,lines)
    assert len(modules)==33 and sum(len(m["roots"]) for m in modules)==290
    (out/"manifest.json").write_text(json.dumps(modules,indent=2,sort_keys=True)+"\n")
    print("BFSS_FIXED52_BLOCK_CHECK_GENERATION_READY",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,default=Path("."))
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    generate(a.repo,a.output)
