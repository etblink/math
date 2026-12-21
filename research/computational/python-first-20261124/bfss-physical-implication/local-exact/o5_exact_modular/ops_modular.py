"""Drop-in exact replacement for ../o5_mass_native_check/ops.py: same API (load_seed, theta, acc, clean, K,
lin, inner, perm, sign), vectors held as residues modulo NP primes < 2^31 (env O5_NPRIMES, default 8),
each carrying an integer upper bound beta >= ||v||_2 propagated rigorously (theta: signed permutation times
1 or i, norm 1; K: <= 16; lin/acc: triangle inequality with |c|). inner(u, w) reconstructs the exact
Gaussian integer <u,w> by CRT only after asserting prod(p) > 2 beta(u) beta(w) + 1 (Cauchy-Schwarz);
otherwise it raises. Coefficients must be integers (Gaussian phases via acc's phase argument).
Exactness: residues < 2^31; products of two residues < 2^62; per-bin accumulation uses float64 bincount
of values < 2^31 with at most 2^21 contributions per bin (< 2^52, exact in float64), then integer mod.
An entry is dropped only if zero modulo every prime: exact since |entry| <= beta < prod(p)/2 (asserted)."""
import os, sys, math, hashlib, numpy as np
from fractions import Fraction
here = os.path.dirname(os.path.abspath(__file__))
from modular import primes_below, is_prime, PERM as perm, SIGN as sign
NP = int(os.environ.get("O5_NPRIMES", "8"))
PR = primes_below(2**31, NP); MOD = math.prod(PR); P = np.array(PR, dtype=np.int64)[:, None]
STATS = {"primes": PR, "modulus_bits": MOD.bit_length(), "max_inner_bound_bits": 0, "inner_calls": 0, "max_beta_bits": 0}
class MVec:
    __slots__ = ("m", "re", "im", "beta")
    def __init__(s, m, re, im, beta):
        s.m, s.re, s.im, s.beta = m, re, im, int(beta)
        STATS["max_beta_bits"] = max(STATS["max_beta_bits"], s.beta.bit_length())
        assert 2 * s.beta < MOD, "vector norm bound exceeds modulus: raise O5_NPRIMES"
    def __len__(s): return int(len(s.m))
ZERO = lambda: MVec(np.zeros(0, np.int64), np.zeros((NP, 0), np.int64), np.zeros((NP, 0), np.int64), 0)
def _vec(w):
    if isinstance(w, MVec): return w
    if isinstance(w, dict):
        if "__parts__" in w: return clean(w)
        assert len(w) == 0, "plain dict vectors other than {} are not supported"
        return ZERO()
    raise TypeError(type(w))
def _int(c):
    if isinstance(c, Fraction): assert c.denominator == 1, "non-integer coefficient"; return int(c.numerator)
    assert isinstance(c, (int, np.integer)), ("non-integer coefficient", type(c)); return int(c)
def _theta_raw(v, a, b):
    k = 3 * (b // 2) + a; odd = b % 2; mask = (np.int64(1) << (k + odd)) - 1
    neg = (np.bitwise_count(v.m & mask).astype(np.int64) & 1).astype(bool)[None, :]
    nm = v.m ^ (np.int64(1) << k)
    mre, mim = np.mod(-v.re, P), np.mod(-v.im, P)
    if odd: return nm, np.where(neg, v.im, mim), np.where(neg, mre, v.re)
    return nm, np.where(neg, mre, v.re), np.where(neg, mim, v.im)
def theta(w, a, b):
    v = _vec(w); nm, re, im = _theta_raw(v, a, b); o = np.argsort(nm, kind="stable")
    return MVec(nm[o], re[:, o], im[:, o], v.beta)
def _scaled(m, re, im, cr, ci):
    """multiply residues by the Gaussian integer cr + i ci"""
    if ci == 0:
        c = np.array([cr % p for p in PR], np.int64)[:, None]; return m, np.mod(c * re, P), np.mod(c * im, P)
    if cr == 0:
        c = np.array([ci % p for p in PR], np.int64)[:, None]; return m, np.mod(-(c * im) % P, P), np.mod(c * re, P)
    a = np.array([cr % p for p in PR], np.int64)[:, None]; b = np.array([ci % p for p in PR], np.int64)[:, None]
    return m, np.mod(np.mod(a * re, P) - np.mod(b * im, P), P), np.mod(np.mod(a * im, P) + np.mod(b * re, P), P)
def _merge(parts, beta):
    parts = [p for p in parts if len(p[0])]
    if not parts: return MVec(np.zeros(0, np.int64), np.zeros((NP, 0), np.int64), np.zeros((NP, 0), np.int64), beta)
    assert len(parts) < 2**21
    M = np.concatenate([p[0] for p in parts]); R = np.concatenate([p[1] for p in parts], axis=1); I = np.concatenate([p[2] for p in parts], axis=1)
    u, inv = np.unique(M, return_inverse=True)
    AR = np.empty((NP, len(u)), np.int64); AI = np.empty_like(AR)
    for j in range(NP):
        AR[j] = np.bincount(inv, weights=R[j].astype(np.float64), minlength=len(u)).astype(np.int64) % PR[j]
        AI[j] = np.bincount(inv, weights=I[j].astype(np.float64), minlength=len(u)).astype(np.int64) % PR[j]
    keep = (AR != 0).any(axis=0) | (AI != 0).any(axis=0)
    return MVec(u[keep], AR[:, keep], AI[:, keep], beta)
def acc(o, w, c=1, phase=0):
    v = _vec(w); c = _int(c)
    if c == 0 or len(v) == 0: o.setdefault("__parts__", []); return
    cr, ci = (c, 0) if phase == 0 else ((0, c) if phase == 1 else (0, -c))
    o.setdefault("__parts__", []).append((_scaled(v.m, v.re, v.im, cr, ci), abs(c) * v.beta))
def clean(o):
    if isinstance(o, MVec): return o
    parts = o.get("__parts__", [])
    return _merge([p for p, _ in parts], sum(b for _, b in parts))
def K(w, a, i):
    v = _vec(w); parts = []
    for b in range(16):
        nm1, re1, im1 = _theta_raw(v, (a + 2) % 3, perm[i][b])
        t = MVec.__new__(MVec); t.m, t.re, t.im = nm1, re1, im1
        nm2, re2, im2 = _theta_raw(t, (a + 1) % 3, b)
        parts.append(_scaled(nm2, re2, im2, 0, sign[i][b]))
    return _merge(parts, 16 * v.beta)
def lin(*parts):
    ps, beta = [], 0
    for c, w in parts:
        c = _int(c); v = _vec(w)
        if c == 0 or len(v) == 0: continue
        ps.append(_scaled(v.m, v.re, v.im, c, 0)); beta += abs(c) * v.beta
    return _merge(ps, beta)
def _crt(res):
    x, M = 0, 1
    for r, p in zip(res, PR):
        t = ((int(r) - x) * pow(M, -1, p)) % p; x += M * t; M *= p
    return x - MOD if x > MOD // 2 else x
def inner(u, w):
    u, w = _vec(u), _vec(w); bound = u.beta * w.beta
    STATS["inner_calls"] += 1; STATS["max_inner_bound_bits"] = max(STATS["max_inner_bound_bits"], bound.bit_length())
    if MOD <= 2 * bound + 1: raise ArithmeticError(f"modulus {MOD.bit_length()} bits too small for bound {bound.bit_length()} bits")
    if len(u) == 0 or len(w) == 0: return 0, 0
    common, iu, iw = np.intersect1d(u.m, w.m, assume_unique=True, return_indices=True)
    a, b = u.re[:, iu], u.im[:, iu]; c, d = w.re[:, iw], w.im[:, iw]
    re = (np.mod(a * c, P).sum(axis=1) + np.mod(b * d, P).sum(axis=1)) % P[:, 0]
    im = (np.mod(a * d, P).sum(axis=1) - np.mod(b * c, P).sum(axis=1)) % P[:, 0]
    return _crt(re), _crt(im)
def load_seed(path):
    sys.path.insert(0, os.path.join(here, "..", "o5_mass_native_check"))
    import importlib.util
    spec = importlib.util.spec_from_file_location("ops_native", os.path.join(here, "..", "o5_mass_native_check", "ops.py"))
    nat = importlib.util.module_from_spec(spec); spec.loader.exec_module(nat)
    d = nat.load_seed(path)                                   # blob-pinned 91c57e1f...
    if os.environ.get("O5_PERTURB_SEED"):
        m0 = min(d); d[m0] = (d[m0][0] + 1, d[m0][1])
    nrm = sum(r * r + i * i for r, i in d.values()); beta = math.isqrt(nrm) + 1
    ms = np.array(sorted(d), dtype=np.int64)
    R = np.stack([np.array([d[m][0] % p for m in ms.tolist()], np.int64) for p in PR])
    I = np.stack([np.array([d[m][1] % p for m in ms.tolist()], np.int64) for p in PR])
    return MVec(ms, R, I, beta)
