import H2Astra3Q4447
import H2Astra3Q4111
import H2Astra3Q823
import H2Astra3Q1531

namespace Core3139HeightTwoLeaves.Astra3Frontier3
open Core3139Prefix Core3139LowFrontier Core3139LowSeed NextDeep NextFour
set_option Elab.async false

/-- The entire 7,11,13,43,103 leaf of the height-two row is empty. -/
theorem stem_empty : Empty base := by
  apply leaf_iff_four.mpr
  intro p hp
  simp only [suffixes4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact @Astra3Q4111.closed
  · exact @Astra3Q4447.closed
  · exact @Astra3Q823.closed
  · exact @Astra3Q1531.closed

theorem row_iff_remaining : Empty Row.height2.state ↔
    (∀ p∈otherLeaves, Empty (after Row.height2.state p)) := by
  refine row_iff_frontier.trans ?_
  constructor
  · exact And.left
  · intro a
    refine ⟨a,?_⟩
    intro p hp
    simp only [suffixes4,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact @Astra3Q4111.closed
    · exact @Astra3Q4447.closed
    · exact @Astra3Q823.closed
    · exact @Astra3Q1531.closed

#print axioms stem_empty
#print axioms row_iff_remaining
end Core3139HeightTwoLeaves.Astra3Frontier3
