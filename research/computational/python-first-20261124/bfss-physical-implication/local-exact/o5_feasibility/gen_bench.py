"""Kernel-cost benchmark for one sparse theta toggle (native convention of ops.py) followed by a
merge sort, on n random Fock entries. Writes Bench_n.lean whose single `decide +kernel` checks the
kernel result against the Python result. Usage: python3 gen_bench.py n seed"""
import random, sys
n, sd = int(sys.argv[1]), int(sys.argv[2]); random.seed(sd)
ms = sorted(random.sample(range(1 << 24), n))
v = [(m, random.randint(-9, 9) or 1, random.randint(-9, 9)) for m in ms]
k, odd = 7, 1   # theta(v, a=1, b=5): k = 3*(5//2)+1 = 7, odd = 1
mask, bit = (1 << (k + odd)) - 1, 1 << k
out = []
for m, r, i in v:
    s = -1 if bin(m & mask).count('1') & 1 else 1
    out.append((m ^ bit, -s * i, s * r))
out.sort()
L = lambda xs: "[" + ", ".join(f"({m}, {r}, {i})" for m, r, i in xs) + "]"
open(f"Bench_{n}.lean", "w").write(f"""set_option maxRecDepth 100000
def popPar : Nat → Nat → Bool
  | 0, _ => false
  | k+1, m => (m % 2 == 1) != popPar k (m / 2)
def tog (k odd : Nat) (e : Nat × Int × Int) : Nat × Int × Int :=
  let s : Int := if popPar 24 (e.1 &&& ((1 <<< (k + odd)) - 1)) then -1 else 1
  (e.1 ^^^ (1 <<< k), if odd == 1 then -s * e.2.2 else s * e.2.1, if odd == 1 then s * e.2.1 else s * e.2.2)
def ins (e : Nat × Int × Int) : List (Nat × Int × Int) → List (Nat × Int × Int)
  | [] => [e]
  | x :: xs => if e.1 ≤ x.1 then e :: x :: xs else x :: ins e xs
def merge : List (Nat × Int × Int) → List (Nat × Int × Int) → List (Nat × Int × Int)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if x.1 ≤ y.1 then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
def msort : Nat → List (Nat × Int × Int) → List (Nat × Int × Int)
  | 0, xs => xs
  | f+1, xs => if xs.length ≤ 1 then xs else
      merge (msort f (xs.take (xs.length / 2))) (msort f (xs.drop (xs.length / 2)))
def v : List (Nat × Int × Int) := {L(v)}
def w : List (Nat × Int × Int) := {L(out)}
theorem bench : msort 40 (v.map (tog {k} {odd})) = w := by decide +kernel
""")
