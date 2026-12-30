"""Averages of polynomial majorants of the three-group profile (floating point, SciPy linear programs; not used by the Lean proof).

    python3 majorants.py

The average is over y = U/3, U ~ Beta(3/2, 3): moments 1, 1/9, 5/297, 35/11583. The limit for K < 7/3 is 2 - 2 S / sqrt(7/3)."""
import json
import numpy as np
from scipy.optimize import linprog, minimize_scalar
m = [1, 1 / 9, 5 / 297, 35 / 11583]; S = 5 / 14 + 7 ** -.5
y = np.concatenate([np.linspace(0, .01, 2001), np.linspace(.01, 1, 6001)])
R = ((2916, -2916), (3904, -2880), (4, 252)); h = sum(np.sqrt(a + b * y) for a, b in R) / 112
out = {"limit": 2 - 2 * S / (7 / 3) ** .5}
for d in (2, 3):
    r = linprog(m[:d + 1], A_ub=-np.vander(y, d + 1, increasing=True), b_ub=-h, bounds=[(None, None)] * (d + 1), method="highs")
    out[f"best_degree_{d}"] = r.fun
out["K_best_degree_2"] = (2 * S / (2 - out["best_degree_2"])) ** 2
def taylor(a, b, y0):
    A = a + b * y0; p = np.poly1d([1 / 16, -1 / 8, 1 / 2, 1])(np.poly1d([b / A, (a - A) / A])) * float(np.sqrt(A)); return p.coeffs[::-1] @ np.array(m)
out["taylor_cubics"] = sum(minimize_scalar(lambda t: taylor(a, b, t), bounds=(.01, .3), method="bounded", options={"xatol": 1e-12}).fun for a, b in R) / 112
def two_point(s, p, a, b):
    c = np.poly1d([1, 3 * p - 2 * s * s, s ** 4 - s * s * p + 3 * p * p, p * p * (s * s + p)])(np.poly1d([b, a])) / (2 * s ** 3 * p); return c.coeffs[::-1] @ np.array(m)
out["cubics_used_in_Lean"] = sum(two_point(s, p, a, b) for (s, p), (a, b) in zip(((101., 2534.), (119., 3529.), (12., 32.)), R)) / 112
print(json.dumps({k: round(float(v), 7) for k, v in out.items()}, indent=1))
