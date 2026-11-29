import H2Astra3Q1531B067
namespace Core3139HeightTwoLeaves.Astra3Q1531
open Core3139Prefix Core3139LowFrontier NextDeep Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
theorem closed : Empty (after base [127,277,383,1531]) := by
  have eq : after base [127,277,383,1531] = p3017.state := by
    rw [state_at_stem]
    simp only [after]
    rw [take_by_shift _ 127 7 1 (by decide) (by decide), take_by_shift _ 277 1 139 (by decide) (by decide), take_by_shift _ 383 7 3 (by decide) (by decide), take_by_shift _ 1531 2 383 (by decide) (by decide)]
    rfl
  rw [eq]
  exact @h3017 (by decide +kernel)

#print axioms closed
end Core3139HeightTwoLeaves.Astra3Q1531
