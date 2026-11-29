import LeafH3Check

namespace Core3139LeafH3
open Core3139LowFrontier Core3139ExponentCover
set_option maxRecDepth 65536
set_option maxHeartbeats 110000000

theorem cut4_281 : excludes false row.forbidden row.precision (after row.state [7,13,47,103,127,281]) := by
  apply by_coarse _ [(31,1),(139,2),(103,1),(127,1),(281,1)] ⟨281,2201600726711,1125899906842624,565811386764727,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 38
  decide +kernel

end Core3139LeafH3
