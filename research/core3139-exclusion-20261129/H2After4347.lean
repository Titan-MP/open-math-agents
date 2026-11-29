import H2Wrap4347
import AstraLowHeightTwo

namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier Core3139ExponentCover

def path43_47 : List ℕ := [7,11,13,43,47]

/-- After the certified 43,47 exclusion, only the other four registered
height-two leaves are needed to close the row. -/
theorem height2_of_four
    (done : ∀ path ∈ height2Paths, path ≠ path43_47 →
      excludes false Row.height2.forbidden Row.height2.precision
        (after Row.height2.state path)) :
    excludes false Row.height2.forbidden Row.height2.precision Row.height2.state := by
  apply height2_of_leaves
  intro path hp
  by_cases h : path = path43_47
  · simpa only [h, path43_47] using leaf_43_47
  · exact done path hp h

#print axioms height2_of_four
example : path43_47 ∈ height2Paths := by decide +kernel
example : (height2Paths.filter (· ≠ path43_47)).length = 4 := by decide +kernel

end Core3139HeightTwoLeaves
