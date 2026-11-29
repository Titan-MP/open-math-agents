import HighAstra47103W011
import HighAstra47103W012
import HighAstra47103W013
import HighAstra47103W014

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w277_383_487 : Excluded (⟨487,1147285030418439,2251799813685248,1147285030418439,false⟩ : State) := by
  apply split _ [(487,1),(383,1),(277,1),(139,1),(103,1),(47,1),(11,1),(3,1)] [751,563,1033,823,617] [7,3,13,19,17,5,0,0,0,0,0,3,7,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w277_383_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,4581003348408377,9007199254740992,4581003348408377,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w277_383_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_383_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,2290857164298307,4503599627370496,2290857164298307,false⟩ : State) rfl (by decide +kernel)

theorem w277_383_823 : Excluded (⟨823,1148245656627597,2251799813685248,1148245656627597,false⟩ : State) := by
  apply split _ [(823,1),(383,1),(277,1),(139,1),(61,1),(47,1),(11,1),(3,1)] [] [3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime383 | exact prime277 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_383 : Excluded (⟨383,143705106479517,281474976710656,143705106479517,false⟩ : State) := by
  apply split _ [(383,1),(277,1),(139,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [751,563,487,823,617] [7,13,19,17,0,0,0,17,3,0,0,3,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime383 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w277_383_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,573801240765731,1125899906842624,573801240765731,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w277_383_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_383_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,286945147889521,562949953421312,286945147889521,false⟩ : State) rfl (by decide +kernel)

theorem w277_751_823 : Excluded (⟨823,143714097238041,281474976710656,143714097238041,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(139,1),(61,1),(11,1),(3,2)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_751 : Excluded (⟨751,17986089933801,35184372088832,17986089933801,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(139,1),(103,1),(61,1),(11,1),(3,2)] [823] [13,7,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_751_823

theorem w277_281_487_823 : Excluded (⟨823,143101315293519,281474976710656,143101315293519,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(281,1),(277,1),(139,1),(11,1),(3,1)] [] [3,5,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime281 | exact prime277 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_281_487 : Excluded (⟨487,17909399119359,35184372088832,17909399119359,false⟩ : State) := by
  apply split _ [(487,1),(281,1),(277,1),(139,1),(103,1),(11,1),(3,1)] [823,617] [7,13,19,17,0,0,3,7,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime281 | exact prime277 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_281_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,35760839018267,70368744177664,35760839018267,false⟩ : State) rfl (by decide +kernel)

theorem w277_281_823 : Excluded (⟨823,17924394728757,35184372088832,17924394728757,false⟩ : State) := by
  apply split _ [(823,1),(281,1),(277,1),(139,1),(61,1),(11,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime281 | exact prime277 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_281 : Excluded (⟨281,2243271758277,4398046511104,2243271758277,false⟩ : State) := by
  apply split _ [(281,1),(277,1),(139,1),(103,1),(61,1),(11,1),(3,1)] [383,487,823,617] [7,0,13,3,19,17,0,5,17,3,0,0,3,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime281 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,286391027806697,562949953421312,286391027806697,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w277_281_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_281_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,4479283737401,8796093022208,4479283737401,false⟩ : State) rfl (by decide +kernel)

theorem w277_563_823 : Excluded (⟨823,35912577339111,70368744177664,35912577339111,false⟩ : State) := by
  apply split _ [(823,1),(563,1),(277,1),(139,1),(61,1),(11,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime563 | exact prime277 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_563 : Excluded (⟨563,4494526690071,8796093022208,4494526690071,false⟩ : State) := by
  apply split _ [(563,1),(277,1),(139,1),(103,1),(61,1),(11,1),(3,1)] [823,617] [13,19,17,0,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_563_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,8974507986323,17592186044416,8974507986323,false⟩ : State) rfl (by decide +kernel)

theorem w277_487_751_823 : Excluded (⟨823,1147356809097147,2251799813685248,1147356809097147,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(139,1),(11,1),(3,2)] [] [3,5,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_487_751 : Excluded (⟨751,143593865537067,281474976710656,143593865537067,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(139,1),(103,1),(11,1),(3,2)] [823] [13,7,0,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_487_751_823

theorem w277_487_563_823 : Excluded (⟨823,286711887936837,562949953421312,286711887936837,false⟩ : State) := by
  apply split _ [(823,1),(563,1),(487,1),(277,1),(139,1),(11,1),(3,1)] [] [7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime563 | exact prime487 | exact prime277 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_487_563 : Excluded (⟨563,35882532755157,70368744177664,35882532755157,false⟩ : State) := by
  apply split _ [(563,1),(487,1),(277,1),(139,1),(103,1),(11,1),(3,1)] [823,617] [13,19,0,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_487_563_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,71648940808841,140737488355328,71648940808841,false⟩ : State) rfl (by decide +kernel)

theorem w277_487_823 : Excluded (⟨823,71805286321659,140737488355328,71805286321659,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(139,1),(47,1),(11,1),(3,2)] [] [5,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_487_617_751 : Excluded (⟨751,286723026007671,562949953421312,286723026007671,false⟩ : State) := by
  apply split _ [(751,1),(617,1),(487,1),(277,1),(139,1),(11,1),(3,1)] [] [13,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime617 | exact prime487 | exact prime277 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_487_617 : Excluded (⟨617,17944050895287,35184372088832,17944050895287,false⟩ : State) := by
  apply split _ [(617,1),(487,1),(277,1),(139,1),(47,1),(11,1),(3,1)] [751] [13,19,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime487 | exact prime277 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w277_487_617_751

theorem w277_487 : Excluded (⟨487,8986566817899,17592186044416,8986566817899,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(139,1),(103,1),(47,1),(11,1),(3,2)] [751,563,823,617] [7,13,5,19,17,7,0,0,5,0,0,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w277_487_563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w277_487_617

theorem w277_823 : Excluded (⟨823,8994091305177,17592186044416,8994091305177,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(139,1),(61,1),(47,1),(11,1),(3,2)] [] [5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_617_751 : Excluded (⟨751,35913972456813,70368744177664,35913972456813,false⟩ : State) := by
  apply split _ [(751,1),(617,1),(277,1),(139,1),(61,1),(11,1),(3,1)] [] [13,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime617 | exact prime277 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_617 : Excluded (⟨617,2247612124461,4398046511104,2247612124461,false⟩ : State) := by
  apply split _ [(617,1),(277,1),(139,1),(61,1),(47,1),(11,1),(3,1)] [751] [13,19,0,17,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime277 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w277_617_751

theorem w277 : Excluded (⟨277,1125627465897,2199023255552,1125627465897,false⟩ : State) := by
  apply split _ [(277,1),(139,1),(103,1),(61,1),(47,1),(11,1),(3,2)] [383,751,281,563,487,823,617] [7,0,13,7,5,3,19,17,5,7,3,0,0,0,5,0,5,17,3,0,0,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @w277_383
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @w277_281
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w277_563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w277_617

theorem whole : Excluded (⟨103,564845551479,1099511627776,564845551479,false⟩ : State) := by
  apply split _ [(139,2),(103,1),(61,1),(47,1),(11,1),(3,2)] [127,191,383,131,263,197,281,563,487,617,277] [0,3,7,0,0,11,7,5,5,3,19,0,0,17,0,5,11,3,0,0,11,3,0,5,17,5,3,0,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 127 7 1 (by decide) (by decide)]
    exact @w127
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 191 6 3 (by decide) (by decide)]
    exact @w191
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @w383
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 131 2 33 (by decide) (by decide)]
    exact @w131
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 263 3 33 (by decide) (by decide)]
    exact @w263
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 197 1 99 (by decide) (by decide)]
    exact @no_three (⟨197,1123985592337,2199023255552,1123985592337,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @w281
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w617
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w277

end Core3139HighClosure.Astra47103
