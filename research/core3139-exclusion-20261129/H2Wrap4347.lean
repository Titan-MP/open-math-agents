import LeafH2W47Batch07

namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier

theorem state_43_47 :
    after Row.height2.state [7,11,13,43,47] =
      (⟨47,507620633,17179869184,8629550761,false⟩ : State) := by
  simp only [after]
  rw [take_by_shift _ 7 3 1 (by decide) (by decide),
      take_by_shift _ 11 2 3 (by decide) (by decide),
      take_by_shift _ 13 1 7 (by decide) (by decide),
      take_by_shift _ 43 2 11 (by decide) (by decide),
      take_by_shift _ 47 4 3 (by decide) (by decide)]
  rfl

/-- The registered height-two prefix ending in 43, 47 has no completion. -/
theorem leaf_43_47 : Empty (after Row.height2.state [7,11,13,43,47]) := by
  rw [state_43_47]
  exact sub_43_47

#print axioms state_43_47
#print axioms leaf_43_47

end Core3139HeightTwoLeaves
