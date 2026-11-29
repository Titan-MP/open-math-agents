import OddNextQ17x61x4861B006
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem excludes_17_61_4861 : Excluded (take (state 17 61) 4861) := by
  unfold state
  simp only [Core3139LowFrontier.after]
  rw [take_form _ 7 3 1 (by decide) (by decide),take_form _ 11 2 3 (by decide) (by decide),take_form _ 13 1 7 (by decide) (by decide),take_form _ 17 1 9 (by decide) (by decide),take_form _ 61 1 31 (by decide) (by decide),take_form _ 4861 1 2431 (by decide) (by decide)]
  exact OddNextQ17x61x4861n146 (by decide +kernel)

#print axioms excludes_17_61_4861
end Core3139OddNext
