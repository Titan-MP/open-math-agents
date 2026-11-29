import LeafOddSplit
namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem next17_127 : Next (state 17 127) {271,277} := by
  apply of_branches _ [(31,1),(139,2),(11,1),(13,1),(17,1),(127,1)] 3 <;> decide +kernel

#print axioms next17_127
end Core3139LeafOdd
