"""Exact multi-prime arithmetic for native Gaussian-integer Fock vectors (FIXED52 native convention, ops.py).
A vector is (masks: int64[n] sorted unique, re: int64[P,n], im: int64[P,n]) holding residues mod each prime.
theta and K are transcribed from ../o5_mass_native_check/ops.py (native Majorana toggles: signed
permutations of basis states times 1 or i), so every vector built from the integer seed by K, integer
linear combinations, is a Gaussian-integer vector; residues are its exact images. All primes < 2^31, so
every product of two residues is < 2^62 and sums of <= 2 such products < 2^63; accumulations reduce mod p
after at most 2^31 additions of values < 2^31. An entry is dropped only if it is 0 modulo every prime, which
is exact whenever |entry| < prod(p)/2 (guaranteed: |entry| <= vector norm bound < prod(p)/2, checked)."""
import numpy as np
PERM = [[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],list(range(8,16))+list(range(8)),list(range(16))]
SIGN = [[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],[1]*16,[1]*8+[-1]*8]
def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):   # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def primes_below(top, count):
    out, n = [], top - 1
    while len(out) < count:
        if is_prime(n): out.append(n)
        n -= 1
    return out
class Ctx:
    def __init__(s, primes):
        assert all(is_prime(p) and p < 2**31 for p in primes) and len(set(primes)) == len(primes)
        s.P = np.array(primes, dtype=np.int64)[:, None]; s.primes = list(primes); s.M = 1
        for p in primes: s.M *= p
    def red(s, x): return np.mod(x, s.P)
    def from_dict(s, d):
        ms = np.array(sorted(d), dtype=np.int64)
        re = np.array([d[m][0] for m in ms.tolist()], dtype=object); im = np.array([d[m][1] for m in ms.tolist()], dtype=object)
        R = np.stack([np.array([int(x) % p for x in re], dtype=np.int64) for p in s.primes])
        I = np.stack([np.array([int(x) % p for x in im], dtype=np.int64) for p in s.primes])
        return (ms, R, I)
    def theta(s, v, a, b):
        m, re, im = v; k = 3 * (b // 2) + a; odd = b % 2; mask = (np.int64(1) << (k + odd)) - 1
        par = (np.bitwise_count(m & mask).astype(np.int64) & 1)        # sign s = (-1)^par
        nm = m ^ (np.int64(1) << k)
        neg = par.astype(bool)[None, :]
        if odd: nre, nim = np.where(neg, im, s.red(-im)), np.where(neg, s.red(-re), re)    # (-s*i, s*r)
        else:   nre, nim = np.where(neg, s.red(-re), re), np.where(neg, s.red(-im), im)    # (s*r, s*i)
        o = np.argsort(nm, kind='stable'); return (nm[o], nre[:, o], nim[:, o])
    def merge(s, parts):
        parts = [p for p in parts if len(p[0])]
        if not parts: return (np.zeros(0, np.int64), np.zeros((len(s.primes), 0), np.int64), np.zeros((len(s.primes), 0), np.int64))
        M = np.concatenate([p[0] for p in parts]); R = np.concatenate([p[1] for p in parts], axis=1); I = np.concatenate([p[2] for p in parts], axis=1)
        u, inv = np.unique(M, return_inverse=True)
        AR = np.zeros((len(s.primes), len(u)), np.int64); AI = np.zeros_like(AR)
        assert len(parts) < 2**31
        for j in range(len(s.primes)):
            np.add.at(AR[j], inv, R[j]); np.add.at(AI[j], inv, I[j])
        AR = s.red(AR); AI = s.red(AI)
        keep = (AR != 0).any(axis=0) | (AI != 0).any(axis=0)
        return (u[keep], AR[:, keep], AI[:, keep])
    def scale(s, v, c):                     # c Gaussian integer (cr, ci)
        cr, ci = (int(c), 0) if not isinstance(c, tuple) else c
        cr = np.array([cr % p for p in s.primes], np.int64)[:, None]; ci = np.array([ci % p for p in s.primes], np.int64)[:, None]
        m, re, im = v
        return (m, s.red(s.red(cr * re) - s.red(ci * im)), s.red(s.red(cr * im) + s.red(ci * re)))
    def lin(s, *parts): return s.merge([s.scale(w, c) for c, w in parts if c != 0])
    def K(s, w, a, i):
        parts = []
        for b in range(16):
            t = s.theta(s.theta(w, (a + 2) % 3, PERM[i][b]), (a + 1) % 3, b)
            parts.append(s.scale(t, (0, SIGN[i][b])))          # multiply by I * sign
        return s.merge(parts)
    def inner(s, u, w):
        """<u,w> = sum conj(u) w, residues per prime of (Re, Im)."""
        common, iu, iw = np.intersect1d(u[0], w[0], assume_unique=True, return_indices=True)
        a, b = u[1][:, iu], u[2][:, iu]; c, d = w[1][:, iw], w[2][:, iw]
        re = s.red(s.red(a * c).sum(axis=1)[:, None] + s.red(b * d).sum(axis=1)[:, None])
        im = s.red(s.red(a * d).sum(axis=1)[:, None] - s.red(b * c).sum(axis=1)[:, None])
        return [int(x) for x in re[:, 0]], [int(x) for x in im[:, 0]]
    def crt(s, residues):
        x, M = 0, 1
        for r, p in zip(residues, s.primes):
            t = ((r - x) * pow(M, -1, p)) % p; x += M * t; M *= p
        return x - s.M if x > s.M // 2 else x
