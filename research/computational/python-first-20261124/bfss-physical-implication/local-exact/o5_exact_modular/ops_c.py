"""Drop-in exact replacement for ../o5_mass_native_check/ops.py backed by libo5fock.so (o5fock.c): same API and
certificate rules as ops_modular.py (integer norm bounds beta propagated rigorously; CRT only after asserting
prod(p) > 2 beta(u) beta(w) + 1; integer coefficients only). Residues uint32 per prime (< 2^31)."""
import os, sys, math, ctypes, numpy as np
from fractions import Fraction
here = os.path.dirname(os.path.abspath(__file__))
from modular import primes_below, PERM as perm, SIGN as sign
NP = int(os.environ.get("O5_NPRIMES", "8"))
PR = primes_below(2**31, NP); MOD = math.prod(PR)
PRA = np.array(PR, dtype=np.uint32); PR64 = np.array(PR, dtype=np.uint64)[:, None]
lib = ctypes.CDLL(os.path.join(here, "libo5fock.so"))
u32p = np.ctypeslib.ndpointer(np.uint32, flags="C_CONTIGUOUS"); u64p = np.ctypeslib.ndpointer(np.uint64, flags="C_CONTIGUOUS")
i32p = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
lib.merge.restype = ctypes.c_int64; lib.merge.argtypes = [ctypes.c_int64, u32p, u32p, ctypes.c_int, u32p, u32p, u32p]
lib.applyK.restype = ctypes.c_int64; lib.applyK.argtypes = [ctypes.c_int64, u32p, u32p, ctypes.c_int, u32p, ctypes.c_int, i32p, i32p, u32p, u32p]
lib.applyTheta.restype = None; lib.applyTheta.argtypes = [ctypes.c_int64, u32p, u32p, ctypes.c_int, u32p, ctypes.c_int, ctypes.c_int, u32p, u32p]
lib.inner.restype = None; lib.inner.argtypes = [ctypes.c_int64, u32p, u32p, ctypes.c_int64, u32p, u32p, ctypes.c_int, u32p, u64p]
PERMA = [np.array(p, np.int32) for p in perm]; SIGNA = [np.array(s, np.int32) for s in sign]
STATS = {"backend": "libo5fock", "primes": PR, "modulus_bits": MOD.bit_length(), "max_inner_bound_bits": 0, "inner_calls": 0, "max_beta_bits": 0}
class MVec:
    __slots__ = ("m", "V", "beta", "srt")
    def __init__(s, m, V, beta, srt=True):
        s.m, s.V, s.beta, s.srt = m, V, int(beta), srt
        STATS["max_beta_bits"] = max(STATS["max_beta_bits"], s.beta.bit_length())
        assert 2 * s.beta < MOD, "vector norm bound exceeds modulus: raise O5_NPRIMES"
    def __len__(s): return int(len(s.m))
def ZERO(beta=0): return MVec(np.zeros(0, np.uint32), np.zeros((2 * NP, 0), np.uint32), beta)
def _vec(w):
    if isinstance(w, MVec): return w
    if isinstance(w, dict):
        if "__parts__" in w: return clean(w)
        assert len(w) == 0, "plain dict vectors other than {} are not supported"; return ZERO()
    raise TypeError(type(w))
def _int(c):
    if isinstance(c, Fraction): assert c.denominator == 1, "non-integer coefficient"; return int(c.numerator)
    assert isinstance(c, (int, np.integer)), ("non-integer coefficient", type(c)); return int(c)
def _merge_arrays(keys, V, beta):
    N = len(keys)
    if N == 0: return ZERO(beta)
    ok = np.empty(N, np.uint32); ov = np.empty(2 * NP * N, np.uint32)
    n = lib.merge(N, np.ascontiguousarray(keys), np.ascontiguousarray(V).ravel(), NP, PRA, ok, ov)
    return MVec(ok[:n].copy(), ov[:2 * NP * n].reshape(2 * NP, n).copy(), beta)
def _scaled_V(v, cr, ci):
    """residues of (cr + i ci) * v as uint32 [2P, n]"""
    R = v.V[0::2].astype(np.uint64); I = v.V[1::2].astype(np.uint64)
    a = np.array([cr % p for p in PR], np.uint64)[:, None]; b = np.array([ci % p for p in PR], np.uint64)[:, None]
    nre = (a * R % PR64 + (PR64 - b * I % PR64)) % PR64
    nim = (a * I % PR64 + b * R % PR64) % PR64
    out = np.empty_like(v.V); out[0::2] = nre.astype(np.uint32); out[1::2] = nim.astype(np.uint32); return out
PRcol = np.array(PR, dtype=np.uint32)[:, None]
def _neg(X):                       # -X mod p for residue rows of one component (shape [P, n])
    return np.where(X == 0, X, PRcol - X)
def _unit_V(V, e):
    """multiply by i^e exactly using only negation/swap (no multiplication)."""
    R, I = V[0::2], V[1::2]
    if e == 0: return V
    out = np.empty_like(V)
    if e == 1: out[0::2], out[1::2] = _neg(I), R
    elif e == 2: out[0::2], out[1::2] = _neg(R), _neg(I)
    else: out[0::2], out[1::2] = I, _neg(R)
    return out
def acc(o, w, c=1, phase=0):
    v = _vec(w); c = _int(c); o.setdefault("__parts__", [])
    if c == 0 or len(v) == 0: return
    e = (0 if phase == 0 else (1 if phase == 1 else 3))
    if c in (1, -1):
        V = _unit_V(v.V, (e + (2 if c < 0 else 0)) % 4); unit = True
    else:
        cr, ci = (c, 0) if e == 0 else ((0, c) if e == 1 else (0, -c)); V = _scaled_V(v, cr, ci); unit = False
    o["__parts__"].append((v.m, V, abs(c) * v.beta, v.srt, unit))
def clean(o):
    """single part: keys are already distinct (they come from one vector), so no merge is needed."""
    if isinstance(o, MVec): return o
    parts = o.get("__parts__", []); beta = sum(p[2] for p in parts)
    if not parts: return ZERO(beta)
    if len(parts) == 1:
        m, V, b, srt, unit = parts[0]
        if unit: return MVec(m, V, beta, srt=srt)        # unit multiple of a vector with no all-zero entries
        keep = (V != 0).any(axis=0)
        return MVec(m[keep], np.ascontiguousarray(V[:, keep]), beta, srt=srt)
    return _merge_arrays(np.concatenate([p[0] for p in parts]), np.concatenate([p[1] for p in parts], axis=1), beta)
def lin(*parts):
    o = {}
    for c, w in parts: acc(o, w, c)
    return clean(o)
def theta(w, a, b):
    """theta is a bijection on masks: output keys are distinct, so no merge is needed; returned unsorted
    (srt=False) and sorted lazily by _sorted() before any operation that needs sorted keys (inner)."""
    v = _vec(w); n = len(v)
    if n == 0: return ZERO(v.beta)
    ok = np.empty(n, np.uint32); ov = np.empty(2 * NP * n, np.uint32)
    lib.applyTheta(n, v.m, np.ascontiguousarray(v.V).ravel(), NP, PRA, a, b, ok, ov)
    return MVec(ok, ov.reshape(2 * NP, n), v.beta, srt=False)
def _sorted(v):
    if v.srt: return v
    o = np.argsort(v.m, kind="stable"); return MVec(v.m[o].copy(), np.ascontiguousarray(v.V[:, o]), v.beta)
def K(w, a, i):
    v = _vec(w); n = len(v)
    if n == 0: return ZERO(16 * v.beta)
    N = 16 * n; ok = np.empty(N, np.uint32); ov = np.empty(2 * NP * N, np.uint32)
    nout = lib.applyK(n, v.m, np.ascontiguousarray(v.V).ravel(), NP, PRA, a, PERMA[i], SIGNA[i], ok, ov)
    return MVec(ok[:nout].copy(), ov[:2 * NP * nout].reshape(2 * NP, nout).copy(), 16 * v.beta)
def _crt(res):
    x, M = 0, 1
    for r, p in zip(res, PR):
        t = ((int(r) - x) * pow(M, -1, p)) % p; x += M * t; M *= p
    return x - MOD if x > MOD // 2 else x
def inner(u, w):
    u, w = _sorted(_vec(u)), _sorted(_vec(w)); bound = u.beta * w.beta
    STATS["inner_calls"] += 1; STATS["max_inner_bound_bits"] = max(STATS["max_inner_bound_bits"], bound.bit_length())
    if MOD <= 2 * bound + 1: raise ArithmeticError(f"modulus {MOD.bit_length()} bits too small for bound {bound.bit_length()} bits")
    if len(u) == 0 or len(w) == 0: return 0, 0
    out = np.zeros(2 * NP, np.uint64)
    lib.inner(len(u), u.m, np.ascontiguousarray(u.V).ravel(), len(w), w.m, np.ascontiguousarray(w.V).ravel(), NP, PRA, out)
    return _crt(out[0::2]), _crt(out[1::2])
def load_seed(path):
    import importlib.util
    spec = importlib.util.spec_from_file_location("ops_native", os.path.join(here, "..", "o5_mass_native_check", "ops.py"))
    nat = importlib.util.module_from_spec(spec); spec.loader.exec_module(nat)
    d = nat.load_seed(path)                                   # blob-pinned 91c57e1f...
    if os.environ.get("O5_PERTURB_SEED"):
        m0 = min(d); d[m0] = (d[m0][0] + 1, d[m0][1])
    nrm = sum(r * r + i * i for r, i in d.values()); beta = math.isqrt(nrm) + 1
    ms = np.array(sorted(d), dtype=np.uint32); V = np.empty((2 * NP, len(ms)), np.uint32)
    for j, p in enumerate(PR):
        V[2 * j] = [d[m][0] % p for m in ms.tolist()]; V[2 * j + 1] = [d[m][1] % p for m in ms.tolist()]
    return MVec(ms, V, beta)
i64p = np.ctypeslib.ndpointer(np.int64, flags="C_CONTIGUOUS")
lib.applyBil.restype = ctypes.c_int64
lib.applyBil.argtypes = [ctypes.c_int64, u32p, u32p, ctypes.c_int, u32p, ctypes.c_int, i32p, i32p, i32p, i32p, i64p, u32p, u32p]
def bilin(w, terms):
    """sum over (coef, (D1, b1), (D2, b2)) of coef * theta(D1, b1) theta(D2, b2) w; exact; beta <= sum |coef| beta(w)."""
    v = _vec(w); terms = [t for t in terms if t[0] != 0]
    beta = sum(abs(int(c)) for c, _, _ in terms) * v.beta; n = len(v)
    if n == 0 or not terms: return ZERO(beta)
    D1 = np.array([t[1][0] for t in terms], np.int32); B1 = np.array([t[1][1] for t in terms], np.int32)
    D2 = np.array([t[2][0] for t in terms], np.int32); B2_ = np.array([t[2][1] for t in terms], np.int32)
    C = np.array([int(t[0]) for t in terms], np.int64)
    N = len(terms) * n; ok = np.empty(N, np.uint32); ov = np.empty(2 * NP * N, np.uint32)
    nout = lib.applyBil(n, v.m, np.ascontiguousarray(v.V).ravel(), NP, PRA, len(terms), D1, B1, D2, B2_, C, ok, ov)
    return MVec(ok[:nout].copy(), ov[:2 * NP * nout].reshape(2 * NP, nout).copy(), beta)
