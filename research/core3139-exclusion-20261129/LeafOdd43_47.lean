import LeafOddSplit
namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem next43_47 : Next (state 43 47) {61,103} := by
  apply of_branches _ [(3,1),(31,1),(139,2),(13,1),(43,1),(47,1)] 6 <;> decide +kernel

#print axioms next43_47
end Core3139LeafOdd
