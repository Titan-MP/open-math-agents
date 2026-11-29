import H2Astra3Q4447B005
namespace Core3139HeightTwoLeaves.Astra3Q4447
open Core3139Prefix Core3139LowFrontier NextDeep Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
theorem closed : Empty (after base [127,257,277,4447]) := by
  have eq : after base [127,257,277,4447] = p258.state := by
    rw [state_at_stem]
    simp only [after]
    rw [take_by_shift _ 127 7 1 (by decide) (by decide), take_by_shift _ 257 1 129 (by decide) (by decide), take_by_shift _ 277 1 139 (by decide) (by decide), take_by_shift _ 4447 5 139 (by decide) (by decide)]
    rfl
  rw [eq]
  exact @h258 (by decide +kernel)

#print axioms closed
end Core3139HeightTwoLeaves.Astra3Q4447
