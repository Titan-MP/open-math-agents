import OddAstra2Q43x61x103B014
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem excludes_43_61_103 : Excluded (take (state 43 61) 103) := by
  unfold state
  simp only [Core3139LowFrontier.after]
  rw [take_form _ 7 3 1 (by decide) (by decide),take_form _ 11 2 3 (by decide) (by decide),take_form _ 13 1 7 (by decide) (by decide),take_form _ 43 2 11 (by decide) (by decide),take_form _ 61 1 31 (by decide) (by decide),take_form _ 103 3 13 (by decide) (by decide)]
  exact OddAstra2Q43x61x103n1027 (by decide +kernel)

#print axioms excludes_43_61_103
end Core3139OddNext
