"""Emit the Gaussian-integer tables of B1 (adapted modes g_P, H for (0,0), T for (0,3), norms, gamma table) as Lean
source, from the exact data of b1_coefficients.py / exact_uniqueness_certificate.py. Usage: python3 -I b1_lean_tables.py OUT."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
out_path = sys.argv[1]
sys.argv = [sys.argv[0], '../o5_mass_native_check']
src = open(os.path.join(here, "b1_coefficients.py")).read()
ns = {"__file__": os.path.join(here, "b1_coefficients.py")}
exec(compile(src[:src.index("flav = lambda")], "b1c", "exec"), ns)
g, n, perm, sign, expand = ns["g"], ns["n"], ns["perm"], ns["sign"], ns["expand"]
def gz(z): return f"⟨{z[0]}, {z[1]}⟩"
def vec(xs): return "![" + ", ".join(xs) + "]"
H, _ = expand(0, 0); _, T = expand(0, 3)
def tab(Mx):
    rows = []
    for Q in range(24):
        ent = []
        for P in range(24):
            a, b = Mx[Q][P]; assert a.denominator == 1 and b.denominator == 1; ent.append(gz((int(a), int(b))))
        rows.append(vec(ent))
    return vec(rows)
L = []
L.append("/-- Integer table of the signed-permutation gamma matrices (`perm`, `sign` of SU2RealGammaProbe). -/")
L.append("def permT : Fin 9 → Fin 16 → Fin 16 := " + vec([vec([str(perm[i][b]) for b in range(16)]) for i in range(9)]))
L.append("def signT : Fin 9 → Fin 16 → ℤ := " + vec([vec([str(sign[i][b]) for b in range(16)]) for i in range(9)]))
L.append("/-- Exact Gaussian-integer adapted mode vectors, index `16 A + α`. -/")
L.append("def gtab : Fin 24 → Fin 48 → GaussianInt := " + vec([vec([gz(z) for z in g[P]]) for P in range(24)]))
L.append("/-- Hermitian norms `∑ |g_P|²` (8 for colour weight 0, 16 otherwise). -/")
L.append("def normT : Fin 24 → ℤ := " + vec([str(x) for x in n]))
L.append("/-- `[K_(0,0), C P] = ∑ Q, Htab Q P • C Q`. -/")
L.append("def Htab : Fin 24 → Fin 24 → GaussianInt := " + tab(H))
L.append("/-- `[K_(0,3), C P] = ∑ Q, Ttab Q P • star (C Q)`. -/")
L.append("def Ttab : Fin 24 → Fin 24 → GaussianInt := " + tab(T))
open(out_path, "w").write("\n".join(L) + "\n")
print("written", out_path, sum(len(l) for l in L), "chars")
