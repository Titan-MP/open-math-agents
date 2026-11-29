import LeafH2W47Batch06
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_277_8191_11953 : Empty ⟨11953,16570469921681,562949953421312,281697988668577,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(8191,1),(11953,1)] [16381] [3,0,53,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_8191 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_8191_11953_16381

theorem sub_43_47_277_8191_16381_17791 : Empty ⟨17791,2120948898511391,72057594037927936,36056131274693647,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(16381,1),(17791,1)] [] [3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_16381 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_8191_16381 : Empty ⟨16381,16570844634539,562949953421312,281704358787163,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(43,1),(47,1),(277,1),(16381,1)] [17791] [3,3,3,31,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_8191_16381_17791

theorem sub_43_47_277_8191_17791 : Empty ⟨17791,1060539187333301,36028797018963968,18029166184666117,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(8191,1),(17791,1)] [] [31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_8191 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_8191 : Empty ⟨8191,8285928111929,281474976710656,140860777902793,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(43,1),(47,1),(277,1),(8191,1)] [8863,11953,16381,17791] [3,0,0,3,53,3,3,3,3,5,3,31,3,0,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_8191_8863
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_8191_11953
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_8191_16381
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_8191_17791

theorem sub_43_47_277_8863_11953 : Empty ⟨11953,64728997229,2199023255552,1100392952893,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(8863,1),(11953,1)] [] [53,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_8863 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_8863 : Empty ⟨8863,32367206261,1099511627776,550242506437,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(43,1),(47,1),(8863,1)] [11953] [53,3,3,5,3,3,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_8863_11953

theorem sub_43_47_277_11953 : Empty ⟨11953,2023009391,68719476736,34391159647,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(11953,1)] [] [53] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277 : Empty ⟨277,1011589319,34359738368,17197018423,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(43,1),(47,1),(277,1)] [751,1117,1663,3613,4447,5503,8191,8863,11953] [7,3,23,3,0,7,3,5,3,0,3,0,3,31,3,53,7,3,5,3,0,3,3,59,5,3,0,3,5,3,19,3,7,3,5,0,3,17,3,3,11,3,0,3,3,0,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @sub_43_47_277_751
  · rw [take_by_shift _ 1117 1 559 (by decide) (by decide)]
    exact @sub_43_47_277_1117
  · rw [take_by_shift _ 1663 7 13 (by decide) (by decide)]
    exact @sub_43_47_277_1663
  · rw [take_by_shift _ 3613 1 1807 (by decide) (by decide)]
    exact @sub_43_47_277_3613
  · rw [take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @sub_43_47_277_4447
  · rw [take_by_shift _ 5503 7 43 (by decide) (by decide)]
    exact @sub_43_47_277_5503
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_8863
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_11953

theorem sub_43_47_751_1117_4447 : Empty ⟨4447,518531375311,17592186044416,8815033380287,false⟩ := by
  apply witness_split _ [(139,1),(751,1),(1117,1),(4447,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_751 | exact prime_1117 | exact prime_4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_751_1117 : Empty ⟨1117,16207749307,549755813888,275531738219,false⟩ := by
  apply witness_split _ [(139,2),(751,1),(1117,1)] [4447] [23,3,7,3,19,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact prime_139 | exact prime_751 | exact prime_1117) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @sub_43_47_751_1117_4447

theorem sub_43_47_751_1663_4447_5503_6007 : Empty ⟨6007,33980621961672259,1152921504606846976,577670573348428403,false⟩ := by
  apply witness_split _ [(139,1),(1663,1),(4447,1),(5503,1),(6007,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_1663 | exact prime_4447 | exact prime_5503 | exact prime_6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_751_1663_4447_5503 : Empty ⟨5503,4248284849877787,144115188075855872,72220842447922379,false⟩ := by
  apply witness_split _ [(139,1),(751,1),(1663,1),(4447,1),(5503,1)] [6007] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_751 | exact prime_1663 | exact prime_4447 | exact prime_5503) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @sub_43_47_751_1663_4447_5503_6007

theorem sub_43_47_751_1663_4447 : Empty ⟨4447,33195756595447,1125899906842624,564327862122599,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(751,1),(1663,1),(4447,1)] [5503] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_751 | exact prime_1663 | exact prime_4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 5503 7 43 (by decide) (by decide)]
    exact @sub_43_47_751_1663_4447_5503

theorem sub_43_47_751_1663 : Empty ⟨1663,1037600667139,35184372088832,17639211341363,false⟩ := by
  apply witness_split _ [(139,2),(43,1),(751,1),(1663,1)] [4447] [23,3,5,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_751 | exact prime_1663) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @sub_43_47_751_1663_4447

theorem sub_43_47_751_3613 : Empty ⟨3613,16217770651,549755813888,275702101067,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(751,1),(3613,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_751 | exact prime_3613) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_751 : Empty ⟨751,8111129689,274877906944,137889204713,false⟩ := by
  apply witness_split _ [(139,2),(13,1),(43,1),(751,1)] [1117,1663,3613] [3,23,3,19,3,5,3,3,0,3,0,3,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_751) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 1117 1 559 (by decide) (by decide)]
    exact @sub_43_47_751_1117
  · rw [take_by_shift _ 1663 7 13 (by decide) (by decide)]
    exact @sub_43_47_751_1663
  · rw [take_by_shift _ 3613 1 1807 (by decide) (by decide)]
    exact @sub_43_47_751_3613

theorem sub_43_47_1117 : Empty ⟨1117,1014333179,34359738368,17243664043,false⟩ := by
  apply witness_split _ [(139,2),(47,1),(1117,1)] [] [23,7,3,31,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_1117) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_1663 : Empty ⟨1663,64936393283,2199023255552,1103918685811,false⟩ := by
  apply witness_split _ [(139,2),(43,1),(47,1),(1663,1)] [] [23,5,31,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_1663) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47 : Empty ⟨47,507620633,17179869184,8629550761,false⟩ := by
  apply witness_split _ [(139,2),(13,1),(43,1),(47,1)] [103,127,277,751,1117,1663] [3,0,3,7,3,23,3,11,3,0,3,31,5,3,7,3,5,3,3,0,3,5,3,0,3,7,0,3,0,3,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_47) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 103 3 13 (by decide) (by decide)]
    exact @sub_43_47_103
  · rw [take_by_shift _ 127 7 1 (by decide) (by decide)]
    exact @sub_43_47_127
  · rw [take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @sub_43_47_277
  · rw [take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @sub_43_47_751
  · rw [take_by_shift _ 1117 1 559 (by decide) (by decide)]
    exact @sub_43_47_1117
  · rw [take_by_shift _ 1663 7 13 (by decide) (by decide)]
    exact @sub_43_47_1663
end Core3139HeightTwoLeaves
