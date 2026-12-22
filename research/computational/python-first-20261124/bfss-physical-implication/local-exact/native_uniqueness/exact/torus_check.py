import sys, numpy as np, pickle
sys.path.insert(0, '/tmp/lm')
from gen_data import GDATA, TORUS, I4
N = 1 << 24; m = np.arange(N, dtype=np.int64)
pm = np.zeros(N, np.int64); acc = np.zeros(N, np.int64)
for j in range(25):
    pm |= acc << j
    if j < 24: acc ^= (m >> j) & 1
zs = []
for t in TORUS:
    (mask, ts), = GDATA[t]
    re = np.zeros(N, np.int64); im = np.zeros(N, np.int64)
    for (ip, sp), (iq, sq), c in ts:
        jp, jq = ip + sp, iq + sq
        Pq = ((pm >> jq) & 1) ^ int(ip < jq) ^ int(iq < jq)
        Pp = ((pm >> jp) & 1) ^ int(ip < jp)
        e = (sq + sp + 2 * Pq + 2 * Pp) % 4
        for k, (a, b) in enumerate(I4):
            sel = e == k; re[sel] += c * a; im[sel] += c * b
    zs.append((re, im))
zero = np.ones(N, bool)
for re, im in zs: zero &= (re == 0) & (im == 0)
S = pickle.load(open('/tmp/natall/native_system.pkl', 'rb')); Z = np.asarray(S['Z'], np.int64); del S
print('torus zero set size', int(zero.sum()), 'equals native Z:', np.array_equal(np.nonzero(zero)[0], Z))
# linear form: z_k(m) = sum_i kappa_k(i) * (1 - 2 bit_i(m)) times a unit?
for kk, (re, im) in enumerate(zs):
    print('torus', kk, 'real part identically zero:', bool((re == 0).all()), 'im at m=0:', int(im[0]))
    kap = [(int(im[0]) - int(im[1 << i])) // 2 for i in range(24)]
    pred = np.full(N, 0, np.int64)
    for i in range(24): pred += kap[i] * (1 - 2 * ((m >> i) & 1))
    print('   kappa', kap, 'linear ok:', bool((pred == im).all()), 'colour-independent:', all(kap[3*a] == kap[3*a+1] == kap[3*a+2] for a in range(8)))
pc3 = [bin(d).count('1') for d in range(8)]
pat = np.zeros(N, np.int64)
for a in range(8): pat += (4 ** a) * np.array(pc3, np.int64)[(m >> (3 * a)) & 7]
B = np.zeros(4 ** 8, bool); B[pat[zero]] = True
print('patterns with zero weight', int(B.sum()), 'pattern determines zero set:', bool((B[pat] == zero).all()))
np.save('/tmp/lm/Bmap.npy', B)
