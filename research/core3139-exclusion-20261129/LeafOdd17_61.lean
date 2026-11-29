import LeafOddSplit
namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem next17_61 : Next (state 17 61) {1663,1951,2287,2683,3613,4447,4861} := by
  apply of_branches _ [(139,2),(11,1),(13,1),(17,1),(61,1)] 7 <;> decide +kernel

#print axioms next17_61
end Core3139LeafOdd
