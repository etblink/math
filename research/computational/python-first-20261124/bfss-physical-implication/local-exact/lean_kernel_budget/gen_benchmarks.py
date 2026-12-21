"""Regenerate the kernel-budget benchmark files (2026-12-21). Run: python3 -I gen_benchmarks.py OUTDIR.
pdot: packed 64-bit words, linear decoding; tdot: divide-and-conquer decoding; kdot: one Kronecker product of two
single huge literals; cdot: Kronecker product of literals split into 8192-bit chunks joined by a balanced tree.
All checked with `decide +kernel` (no native_decide) on Lean 4.34.1."""
import random, sys, os
sys.set_int_max_str_digits(0)
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
CH = 8192
def tree(names, lo, hi):
    if hi - lo == 1: return names[lo]
    mid = (lo + hi) // 2
    return f"({tree(names, lo, mid)} + ({tree(names, mid, hi)}) * 2 ^ {CH*(mid-lo)})"
def kron(n, chunked, seed=2):
    random.seed(seed); Bw = 80
    a = [random.randint(0, 2**30) for _ in range(n)]; b = [random.randint(0, 2**30) for _ in range(n)]
    c = sum(x*y for x, y in zip(a, b))
    pa = sum(x << (Bw*i) for i, x in enumerate(a)); pbr = sum(y << (Bw*(n-1-i)) for i, y in enumerate(b))
    L = ["set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
         "def kdot (A Brev n w : Nat) : Nat := (A * Brev) / 2 ^ (w * (n - 1)) % 2 ^ w"]
    for nm, P in (("a", pa), ("b", pbr)):
        if not chunked: L.append(f"def {nm.upper()} : Nat := 0x{P:x}"); continue
        nch = (n*Bw + CH - 1)//CH; names = []
        for j in range(nch):
            L.append(f"def {nm}{j} : Nat := 0x{(P >> (CH*j)) & ((1<<CH)-1):x}"); names.append(f"{nm}{j}")
        L.append(f"def {nm.upper()} : Nat := {tree(names, 0, nch)}")
    L.append(f"theorem t : kdot A B {n} {Bw} = {c} := by decide +kernel")
    open(os.path.join(out, f"{'c' if chunked else 'k'}dot{n}.lean"), "w").write("\n".join(L) + "\n")
kron(32768, False); kron(32768, True)
