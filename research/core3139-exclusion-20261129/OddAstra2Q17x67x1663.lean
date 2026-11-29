import OddAstra2Q17x67x1663B009
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem excludes_17_67_1663 : Excluded (take (state 17 67) 1663) := by
  unfold state
  simp only [Core3139LowFrontier.after]
  rw [take_form _ 7 3 1 (by decide) (by decide),take_form _ 11 2 3 (by decide) (by decide),take_form _ 13 1 7 (by decide) (by decide),take_form _ 17 1 9 (by decide) (by decide),take_form _ 67 2 17 (by decide) (by decide),take_form _ 1663 7 13 (by decide) (by decide)]
  exact OddAstra2Q17x67x1663n328 (by decide +kernel)

#print axioms excludes_17_67_1663
end Core3139OddNext
