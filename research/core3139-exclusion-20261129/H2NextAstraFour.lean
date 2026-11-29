import H2NextAstraLeaf
import AstraLowRows

namespace Core3139HeightTwoLeaves.NextFour
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139ExponentCover
open NextDeep
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option Elab.async false

def otherLeaves : List (List ℕ) :=
  [[7,11,13,31,61],[7,11,13,31,103],[7,11,13,31,127]]

/-- The three earlier five-prime leaves and these four nine-prime obligations
suffice, and every one of them transfers back to the original interval. -/
theorem row_iff_frontier : Empty Row.height2.state ↔
    (∀ p∈otherLeaves, Empty (after Row.height2.state p)) ∧
    (∀ p∈suffixes4, Empty (after base p)) := by
  refine (row_iff_leaves Row.height2).trans ?_
  constructor
  · intro H
    refine ⟨?_,leaf_iff_four.mp (@H stem (by decide))⟩
    intro p hp
    exact @H p (by
      have sub : ∀ p∈otherLeaves, p ∈ paths Row.height2 := by decide
      exact sub p hp)
  · rintro ⟨others,four⟩ p hp
    simp only [paths,height2Paths,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact @others [7,11,13,31,61] (by decide)
    · exact @others [7,11,13,31,103] (by decide)
    · exact @others [7,11,13,31,127] (by decide)
    · exact @leaf_43_47
    · intro T R lo hi M
      exact (leaf_iff_four.mpr four) lo hi M

#print axioms forced_suffix4
#print axioms model_iff_suffix4
#print axioms leaf_iff_four
#print axioms row_iff_frontier
end Core3139HeightTwoLeaves.NextFour
