"""Lookup tables for the zero-weight test (NativeInZData.lean): entry v < 4096 packs 16 + P_k(v) in four 6-bit lanes,
P_k(v) = sum_{a<4} eps_k(a + 4h) (3 - 2 bitcount(octal digit a of v)). Checks the test equals the native zero-weight set."""
import numpy as np, json, sys
pc = [0, 1, 1, 2, 1, 2, 2, 3]
E = [[-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,1,1,-1,-1],[-1,1,1,-1,-1,1,1,-1],[-1,1,-1,1,-1,1,-1,1]]
def entry(v, half):
    e = 0
    for k in range(4):
        P = sum(E[k][a + 4 * half] * (3 - 2 * pc[(v >> (3 * a)) & 7]) for a in range(4)); assert -12 <= P <= 12
        e |= (16 + P) << (6 * k)
    return e
TL = [entry(v, 0) for v in range(4096)]; TH = [entry(v, 1) for v in range(4096)]
C = sum(32 << (6 * k) for k in range(4))
N = 1 << 24; m = np.arange(N, dtype=np.int64)
ok = (np.array(TL, np.int64)[m & 4095] + np.array(TH, np.int64)[m >> 12]) == C
Z = np.array(json.load(open(sys.argv[1]))['states'])
assert np.array_equal(np.nonzero(ok)[0], Z)
lit = lambda T: sum(x << (24 * i) for i, x in enumerate(T))
json.dump({'TL': hex(lit(TL)), 'TH': hex(lit(TH)), 'C': C}, open(sys.argv[2], 'w'))
print('tables ok', int(ok.sum()))
