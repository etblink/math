import PointPowers

/-! LOCAL CANDIDATE, not qualified. Representative tables `goods_abc`, powers up to six, at the integer points 012 112. -/

set_option maxRecDepth 100000

namespace FCP.PointsHigh
open FCP.PointPowers

point_table 0 1 2 6
point_table 1 1 2 6

#print axioms goods_012
#print axioms goods_112

end FCP.PointsHigh
