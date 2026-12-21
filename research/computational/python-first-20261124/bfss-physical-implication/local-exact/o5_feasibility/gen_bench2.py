"""Kernel benchmark with data packed in one Nat literal (104-bit fields: 24-bit mask, two 40-bit
offset integers). Checks msort (map tog (decode v)) = decode w by `decide +kernel`."""
import random, sys
n, sd = int(sys.argv[1]), int(sys.argv[2]); random.seed(sd)
ms = sorted(random.sample(range(1 << 24), n))
v = [(m, random.randint(-9, 9) or 1, random.randint(-9, 9)) for m in ms]
k, odd = 7, 1
mask, bit = (1 << (k + odd)) - 1, 1 << k
out = []
for m, r, i in v:
    s = -1 if bin(m & mask).count('1') & 1 else 1
    out.append((m ^ bit, -s * i, s * r))
out.sort()
OFF = 1 << 39
def pack(xs):
    N = 0
    for m, r, i in reversed(xs):
        N = (N << 104) | (m << 80) | ((r + OFF) << 40) | (i + OFF)
    return N
open(f"Pk_{n}.lean", "w").write(f"""def popPar : Nat → Nat → Bool
  | 0, _ => false
  | k+1, m => (m % 2 == 1) != popPar k (m / 2)
def tog (k odd : Nat) (e : Nat × Int × Int) : Nat × Int × Int :=
  let s : Int := if popPar 24 (e.1 &&& ((1 <<< (k + odd)) - 1)) then -1 else 1
  (e.1 ^^^ (1 <<< k), if odd == 1 then -s * e.2.2 else s * e.2.1, if odd == 1 then s * e.2.1 else s * e.2.2)
def merge : Nat → List (Nat × Int × Int) → List (Nat × Int × Int) → List (Nat × Int × Int)
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | f+1, x :: xs, y :: ys => if x.1 ≤ y.1 then x :: merge f xs (y :: ys) else y :: merge f (x :: xs) ys
def msort : Nat → List (Nat × Int × Int) → List (Nat × Int × Int)
  | 0, xs => xs
  | f+1, xs => if xs.length ≤ 1 then xs else
      merge xs.length (msort f (xs.take (xs.length / 2))) (msort f (xs.drop (xs.length / 2)))
def ent (N : Nat) : Nat × Int × Int :=
  ((N >>> 80) &&& 0xFFFFFF, (((N >>> 40) &&& 0xFFFFFFFFFF : Nat) : Int) - {OFF}, ((N &&& 0xFFFFFFFFFF : Nat) : Int) - {OFF})
def decode : Nat → Nat → List (Nat × Int × Int)
  | 0, _ => []
  | f+1, N => ent N :: decode f (N >>> 104)
def v : Nat := {hex(pack(v))}
def w : Nat := {hex(pack(out))}
theorem bench : msort 40 ((decode {n} v).map (tog {k} {odd})) = decode {n} w := by decide +kernel
""")
