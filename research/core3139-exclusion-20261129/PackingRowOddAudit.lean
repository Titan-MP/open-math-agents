import PackingRowOdd
open Core3139PackingRow Core3139LowFrontier
#print axioms packed_odd
#print axioms unpacked_odd
#print axioms excludes_odd_61_103
#print axioms odd31_of_seven
example : oddPath ∈ odd31Paths := by decide +kernel
example : (odd31Paths.filter (· ≠ oddPath)).length = 7 := by decide +kernel
