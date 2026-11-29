import H2Astra3Q4111B015
namespace Core3139HeightTwoLeaves.Astra3Q4111
open Core3139Prefix Core3139LowFrontier NextDeep Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
theorem closed : Empty (after base [127,257,277,4111]) := by
  have eq : after base [127,257,277,4111] = p693.state := by
    rw [state_at_stem]
    simp only [after]
    rw [take_by_shift _ 127 7 1 (by decide) (by decide), take_by_shift _ 257 1 129 (by decide) (by decide), take_by_shift _ 277 1 139 (by decide) (by decide), take_by_shift _ 4111 4 257 (by decide) (by decide)]
    rfl
  rw [eq]
  exact @h693 (by decide +kernel)

#print axioms closed
end Core3139HeightTwoLeaves.Astra3Q4111
