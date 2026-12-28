"""Exact: shares of the spherical harmonics of degree l-2, l, l+2 in (n_i n_j - delta_ij/9)(n_0 + i n_1)^l on the unit sphere of R^9.
In PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md these are the EXPECTED shares of the labels in the trial functions of EPW1.
The computation is exact; that it describes the trial functions is not proved."""
from fractions import Fraction as F
up, down = (lambda l: F(l + 7, 2 * l + 7)), (lambda l: F(l, 2 * l + 7))
def shares(l):
    u, d = up(l) * up(l + 1), (down(l) * down(l - 1) if l else F(0))
    return [x / F(8, 9) for x in (d, F(8, 9) - u - d, u)]
for l in range(0, 41, 2):
    s = shares(l)
    assert sum(s) == 1 and s[1] == F(7 * l * (l + 7), 4 * (2 * l + 5) * (2 * l + 9)) and (l == 0 or min(s) > 0)
    if l <= 6: print(l, (l - 2, l, l + 2), [str(x) for x in s])
print("PASS")
