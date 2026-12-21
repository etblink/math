"""Decompose the transverse quartic Q_bc = sum_{j=3}^{8} K_{b j} K_{c j} (Spin(6)-invariant) in adapted modes:
normal-ordered f^dag^4 (baryon B^dag(T)), f^4 (B(T')), f^dag f^dag f f (flavour-contracted -> u(6) words), f^dag f, constant.
Float coefficients (validation stage); flavour structure and SU(4) contraction patterns are asserted."""
import os, sys, itertools, json, numpy as np; sys.argv = ['x', '../o5_mass_native_check']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fock_sim import bilinear_terms, Kmat
TOL = 1e-11
def normal_order(ops):
    """ops: tuple of (dag, P), product left-to-right. Returns {normal-ordered tuple: coeff} (creators ascending
    by P, then annihilators ascending)."""
    out = {}; stack = [(1.0, tuple(ops))]
    while stack:
        c, m = stack.pop()
        done = True
        for i in range(len(m) - 1):
            (d1, p1), (d2, p2) = m[i], m[i + 1]
            key1 = (0 if d1 else 1, p1); key2 = (0 if d2 else 1, p2)
            if key1 == key2: done = True; m = None; break          # repeated identical operator: zero
            if key1 > key2:
                swapped = m[:i] + (m[i + 1], m[i]) + m[i + 2:]
                stack.append((-c, swapped))
                if (not d1) and d2 and p1 == p2: stack.append((c, m[:i] + m[i + 2:]))   # f_P f^dag_P = 1 - f^dag_P f_P
                done = False; break
        if m is None: continue
        if done: out[m] = out.get(m, 0) + c
    return {k: v for k, v in out.items() if abs(v) > TOL}
def op_terms(Am):
    d = {}
    for c, ops in bilinear_terms(Am):
        for m, v in normal_order(tuple((dag, P) for dag, P in ops)).items(): d[m] = d.get(m, 0) + c * v
    return {m: v for m, v in d.items() if abs(v) > TOL}
def mul(X, Y):
    d = {}
    for m1, v1 in X.items():
        for m2, v2 in Y.items():
            for m, v in normal_order(m1 + m2).items(): d[m] = d.get(m, 0) + v1 * v2 * v
    return {m: v for m, v in d.items() if abs(v) > TOL}
def classify(Q):
    cls = {}
    for m, v in Q.items():
        key = tuple(dag for dag, _ in m); cls.setdefault(key, {})[m] = v
    return cls
res = {}
if __name__ != "__main__": pass
Kt = {(a, j): op_terms(Kmat(a, j)) for a in range(3) for j in range(3, 9)}
res["transverse_K_shapes"] = sorted({tuple(tuple(dag for dag, _ in m) for m in Kt[a, j]) for (a, j) in [(0, 3)]})
if __name__ == "__main__":
  for (b, c) in [(0, 0), (0, 1), (1, 1)]:
      Q = {}
      for j in range(3, 9):
          for m, v in mul(Kt[b, j], Kt[c, j]).items(): Q[m] = Q.get(m, 0) + v
      Q = {m: v for m, v in Q.items() if abs(v) > TOL}
      cls = classify(Q)
      info = {str(k): len(v) for k, v in cls.items()}
      # f^dag^4: assert epsilon contraction in flavour (A = P // 6) and extract T_l
      cre = cls.get((True, True, True, True), {})
      flav_ok = all(sorted(P // 6 for _, P in m) == [0, 1, 2, 3] for m in cre)
      info["creation_flavours_distinct"] = flav_ok
      # f^dag f^dag f f: flavour pattern must be delta-contracted (creators' flavours = annihilators' flavours)
      mix = cls.get((True, True, False, False), {})
      info["mixed_flavour_contracted"] = all(sorted(P // 6 for d, P in m if d) == sorted(P // 6 for d, P in m if not d) for m in mix)
      one = cls.get((True, False), {}); info["bilinear_flavour_diagonal"] = all(m[0][1] // 6 == m[1][1] // 6 for m in one)
      info["constant"] = complex(Q.get((), 0))
      res[f"Q{b}{c}"] = info
  print(json.dumps(res, indent=1, default=str))
