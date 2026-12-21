"""Compare the bound model singlet with all exact native quadratic moments <K_ai P_k seed, K_bj P_k seed>
(native_moments_result.json): model value = (1/24) <rho(K_ai) S_k, rho(K_bj) S_k>_model, S_k = sum_p c_kp e_kp."""
import os, sys, json, numpy as np; sys.argv = ['x', '../o5_mass_native_check']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from howe_model import *
b = json.load(open("bind_seed_result.json"))["coefficients"]; nat = json.load(open("native_moments_result.json"))
out = {}; worst = 0.0
for k in range(7):
    s = build_sector(k); r = s.I.shape[1]
    Sk = s.I @ np.array([complex(*b[f"{k},{p}"]) for p in range(r)])
    RK = {(a, i): s.op(hK[a, i]) @ Sk for a in range(3) for i in range(3)}
    w = 0.0
    for key, val in nat[str(k)]["moments"].items():
        p_, q_ = key.split("|"); mv = s.inner(RK[int(p_[0]), int(p_[1])], RK[int(q_[0]), int(q_[1])]) / 24
        nv = float(F(val[0])) + 1j * float(F(val[1])); scale = max(1.0, abs(nv))
        w = max(w, abs(mv - nv) / scale)
    out[k] = w; worst = max(worst, w)
print("max relative deviation per sector:", out, "overall", worst)
json.dump({"per_sector_max_rel_dev": out, "moments_compared": 567}, open("check_moments_result.json", "w"), indent=1)
