import LeafOddSplit
namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem next17_103 : Next (state 17 103) {271,277} := by
  apply of_branches _ [(31,1),(139,2),(11,1),(17,1),(103,1)] 4 <;> decide +kernel

#print axioms next17_103
end Core3139LeafOdd
