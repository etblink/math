import PointPowers

/-! LOCAL CANDIDATE, not qualified. The representative tables at the three points of the sixth moment.

`goods_abc` holds the squared lengths of `hop^k R`, `k ≤ 3`, for the 18 representatives at `(a, b, c)`;
`sixth_total`: the totals. At `(1,0,0)` the total is `6400471203840 / 64`. -/

set_option maxRecDepth 100000

namespace FCP.PointsSix
open FCP.PointPowers FCP.TriangleData

point_table 1 0 0 3
point_table 0 1 1 3
point_table 1 1 1 3

theorem sixth_total : (total fun r => (vals_100.getD r []).getD 3 0) = 100007362560 ∧
    (total fun r => (vals_011.getD r []).getD 3 0) = 1362267916800 ∧
    (total fun r => (vals_111.getD r []).getD 3 0) = 5505875746560 := by decide +kernel

#print axioms goods_100
#print axioms goods_011
#print axioms goods_111
#print axioms sixth_total

end FCP.PointsSix
