import PointPowers

/-! LOCAL CANDIDATE, not qualified. Representative tables `goods_abc`, powers up to six, at the integer points 013 122. -/

set_option maxRecDepth 100000

namespace FCP.PointsHigh
open FCP.PointPowers

point_table 0 1 3 6
point_table 1 2 2 6

#print axioms goods_013
#print axioms goods_122

end FCP.PointsHigh
