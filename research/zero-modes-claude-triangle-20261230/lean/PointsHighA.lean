import PointPowers

/-! LOCAL CANDIDATE, not qualified. Representative tables `goods_abc`, powers up to six, at the integer points 100 011 111. -/

set_option maxRecDepth 100000

namespace FCP.PointsHigh
open FCP.PointPowers

point_table 1 0 0 6
point_table 0 1 1 6
point_table 1 1 1 6

#print axioms goods_100
#print axioms goods_011
#print axioms goods_111

end FCP.PointsHigh
