import LeafOddSplit
namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem next43_61 : Next (state 43 61) {71,103} := by
  apply of_branches _ [(3,2),(139,2),(13,1),(43,1),(61,1)] 6 <;> decide +kernel

#print axioms next43_61
end Core3139LeafOdd
