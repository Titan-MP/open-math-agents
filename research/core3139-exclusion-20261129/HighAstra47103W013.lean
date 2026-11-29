import HighAstra47103W012

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w131_487 : Excluded (⟨487,17901366938751,35184372088832,17901366938751,false⟩ : State) := by
  apply split _ [(487,1),(139,2),(131,1),(103,1),(47,1),(3,1)] [751,563,823,617,523] [7,3,13,0,0,0,0,0,5,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime139 | exact prime131 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,71478507705793,140737488355328,71478507705793,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,35744800651163,70368744177664,35744800651163,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w131_487_523

theorem w131_823 : Excluded (⟨823,17916355822773,35184372088832,17916355822773,false⟩ : State) := by
  apply split _ [(823,1),(139,2),(131,1),(61,1),(47,1),(3,1)] [] [3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime139 | exact prime131 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_523_751_823 : Excluded (⟨823,1142936629133997,2251799813685248,1142936629133997,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(139,2),(61,1),(3,1)] [] [3,3,11,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_523_751 : Excluded (⟨751,143040671689917,281474976710656,143040671689917,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(139,2),(103,1),(61,1),(3,1)] [823] [3,13,3,0,11,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime139 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_523_751_823

theorem w131_523_823 : Excluded (⟨823,71528657216109,140737488355328,71528657216109,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(139,2),(61,1),(47,1),(3,1)] [] [3,3,11,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime139 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_523 : Excluded (⟨523,8951946164349,17592186044416,8951946164349,false⟩ : State) := by
  apply split _ [(523,1),(139,2),(103,1),(61,1),(47,1),(3,1)] [751,563,823,617] [3,13,0,0,3,17,0,0,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,35744295677507,70368744177664,35744295677507,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,17874921629137,35184372088832,17874921629137,false⟩ : State) rfl (by decide +kernel)

theorem w131_277_751_823 : Excluded (⟨823,570501416308587,1125899906842624,570501416308587,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(139,1),(131,1),(61,1),(3,1)] [] [3,3,3,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime131 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_277_751 : Excluded (⟨751,71399326706907,140737488355328,71399326706907,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(139,1),(131,1),(103,1),(61,1),(3,1)] [823] [3,13,3,0,5,3,5,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime139 | exact prime131 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_751_823

theorem w131_277_487_751_823 : Excluded (⟨823,4554658848234129,9007199254740992,4554658848234129,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(139,1),(131,1),(3,1)] [1571] [3,5,3,0,11,7,3,7,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,18207045930218363,36028797018963968,18207045930218363,false⟩ : State) rfl (by decide +kernel)

theorem w131_277_487_751 : Excluded (⟨751,570024132889569,1125899906842624,570024132889569,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(139,1),(131,1),(103,1),(3,1)] [823] [3,13,0,5,3,5,11,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_487_751_823

theorem w131_277_487_823 : Excluded (⟨823,285045227519313,562949953421312,285045227519313,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(139,1),(131,1),(47,1),(3,1)] [] [3,7,3,11,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_277_487_523_751_823 : Excluded (⟨823,18183867004782057,36028797018963968,18183867004782057,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(487,1),(277,1),(139,1),(3,1)] [1667] [3,5,11,7,0,3,11,7,5,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72691861623433307,144115188075855872,72691861623433307,false⟩ : State) rfl (by decide +kernel)

theorem w131_277_487_523_751 : Excluded (⟨751,2275745202299577,4503599627370496,2275745202299577,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(487,1),(277,1),(139,1),(103,1),(3,1)] [823,1667] [3,13,5,0,3,5,11,7,0,3,11,7,5,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_487_523_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9097523386650827,18014398509481984,9097523386650827,false⟩ : State) rfl (by decide +kernel)

theorem w131_277_487_523_823 : Excluded (⟨823,1138004992309929,2251799813685248,1138004992309929,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(487,1),(277,1),(139,1),(47,1),(3,1)] [1667] [3,5,3,7,11,7,0,3,11,7,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4549290940481179,9007199254740992,4549290940481179,false⟩ : State) rfl (by decide +kernel)

theorem w131_277_487_523 : Excluded (⟨523,142423468053369,281474976710656,142423468053369,false⟩ : State) := by
  apply split _ [(523,1),(487,1),(277,1),(139,1),(103,1),(47,1),(3,1)] [751,563,823,617] [3,13,0,3,0,7,0,0,5,3,11,7,7,3,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_277_487_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,568683776695367,1125899906842624,568683776695367,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_487_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,284386018734397,562949953421312,284386018734397,false⟩ : State) rfl (by decide +kernel)

theorem w131_277_487 : Excluded (⟨487,35673947064993,70368744177664,35673947064993,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(139,1),(131,1),(103,1),(47,1),(3,1)] [751,563,823,617,523] [7,3,13,0,0,7,0,0,5,0,3,5,3,11,7,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,142442781543199,281474976710656,142442781543199,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,71232444463109,140737488355328,71232444463109,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w131_277_487_523

theorem w131_277_823 : Excluded (⟨823,35703816999339,70368744177664,35703816999339,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(139,1),(131,1),(61,1),(47,1),(3,1)] [] [3,7,3,3,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime139 | exact prime131 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_277_523_751_823 : Excluded (⟨823,2277650692590771,4503599627370496,2277650692590771,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(277,1),(139,1),(61,1),(3,1)] [] [3,5,3,7,11,7,3,5,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_277_523_751 : Excluded (⟨751,285052273799331,562949953421312,285052273799331,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(277,1),(139,1),(103,1),(61,1),(3,1)] [823] [3,13,3,0,5,11,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_523_751_823

theorem w131_277_523_823 : Excluded (⟨823,142542719775987,281474976710656,142542719775987,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(277,1),(139,1),(61,1),(47,1),(3,1)] [] [3,7,3,11,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime277 | exact prime139 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_277_523 : Excluded (⟨523,17839489838307,35184372088832,17839489838307,false⟩ : State) := by
  apply split _ [(523,1),(277,1),(139,1),(103,1),(61,1),(47,1),(3,1)] [751,563,823,617] [3,13,0,0,7,3,17,0,0,5,3,11,7,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_277_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,71231438148701,140737488355328,71231438148701,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,35621246699791,70368744177664,35621246699791,false⟩ : State) rfl (by decide +kernel)

theorem w131_277 : Excluded (⟨277,4468399940379,8796093022208,4468399940379,false⟩ : State) := by
  apply split _ [(277,1),(139,1),(131,1),(103,1),(61,1),(47,1),(3,1)] [383,751,281,563,487,823,617,523] [7,3,0,13,3,0,0,0,7,0,3,5,17,3,0,0,0,3,5,3,11,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime139 | exact prime131 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,570465725721719,1125899906842624,570465725721719,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,8905109101039,17592186044416,8905109101039,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,17841908981797,35184372088832,17841908981797,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w131_277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,8922339039527,17592186044416,8922339039527,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w131_277_523

theorem w131 : Excluded (⟨131,2242265674053,4398046511104,2242265674053,false⟩ : State) := by
  apply split _ [(139,2),(131,1),(103,1),(61,1),(47,1),(3,1)] [191,383,751,281,563,487,823,617,523,277] [3,7,0,0,13,11,3,0,0,0,3,0,5,17,5,3,0,0,3,0,5,0,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime139 | exact prime131 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 191 6 3 (by decide) (by decide)]
    exact @no_three (⟨191,142757581248041,281474976710656,142757581248041,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,286262584387433,562949953421312,286262584387433,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,4468628754673,8796093022208,4468628754673,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,8953160102779,17592186044416,8953160102779,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w131_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,4477274824889,8796093022208,4477274824889,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w131_523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w131_277

theorem w263_751_823 : Excluded (⟨823,574746335491857,1125899906842624,574746335491857,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(263,1),(139,2),(61,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime263 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w263_751 : Excluded (⟨751,71930586337377,140737488355328,71930586337377,false⟩ : State) := by
  apply split _ [(751,1),(263,1),(139,2),(103,1),(61,1),(3,1)] [823] [13,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime263 | exact prime139 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w263_751_823

theorem w263_487_751_823 : Excluded (⟨823,4588548612861219,9007199254740992,4588548612861219,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(263,1),(139,2),(3,1)] [] [7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime263 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w263_487_751 : Excluded (⟨751,574265500759059,1125899906842624,574265500759059,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(263,1),(139,2),(103,1),(3,1)] [823] [13,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime263 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w263_487_751_823

theorem w263_487_823 : Excluded (⟨823,287166158195043,562949953421312,287166158195043,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(263,1),(139,2),(47,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime263 | exact prime139 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w263_487 : Excluded (⟨487,35939385533523,70368744177664,35939385533523,false⟩ : State) := by
  apply split _ [(487,1),(263,1),(139,2),(103,1),(47,1),(3,1)] [751,563,823,617] [7,13,0,0,0,0,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime263 | exact prime139 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w263_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,143502652874989,281474976710656,143502652874989,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w263_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,71762462375999,140737488355328,71762462375999,false⟩ : State) rfl (by decide +kernel)

theorem w263_277_751_823_1051 : Excluded (⟨1051,4577076248399427,9007199254740992,4577076248399427,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(751,1),(277,1),(139,1),(61,1),(3,1)] [] [11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

end Core3139HighClosure.Astra47103
