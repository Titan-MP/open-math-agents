import LeafH3Check

namespace Core3139LeafH3
open Core3139LowFrontier Core3139ExponentCover
set_option maxRecDepth 65536
set_option maxHeartbeats 110000000

theorem cut6_0 : excludes false row.forbidden row.precision (after row.state [7,13,61,71,127]) := by
  apply by_coarse _ [(139,2),(13,1),(61,1),(71,1),(127,1)] ⟨127,138154443401,70368744177664,35505691954057,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 38
  decide +kernel

end Core3139LeafH3
