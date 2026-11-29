import HighAstra47103W011

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w191_277_751_823 : Excluded (⟨823,9149797524155277,18014398509481984,9149797524155277,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(191,1),(139,1),(61,1),(11,1),(3,1)] [] [3,5,3,11,7,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime191 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_277_751 : Excluded (⟨751,1145114392451997,2251799813685248,1145114392451997,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(191,1),(139,1),(103,1),(61,1),(11,1),(3,1)] [823] [3,13,5,3,0,11,7,7,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime191 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_277_751_823

theorem w191_277_1033 : Excluded (⟨1033,143191280402241,281474976710656,143191280402241,false⟩ : State) := by
  apply split _ [(1033,1),(277,1),(191,1),(139,1),(103,1),(61,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime277 | exact prime191 | exact prime139 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_277_487_751_823 : Excluded (⟨823,73048383512518359,144115188075855872,73048383512518359,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(191,1),(139,1),(11,1),(3,1)] [] [3,3,5,11,7,5,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_277_487_751 : Excluded (⟨751,9142142772526599,18014398509481984,9142142772526599,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(191,1),(139,1),(103,1),(11,1),(3,1)] [823] [3,13,5,0,5,11,7,7,5,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_277_487_751_823

theorem w191_277_487_1033 : Excluded (⟨1033,1143182845178547,2251799813685248,1143182845178547,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(277,1),(191,1),(139,1),(103,1),(3,1)] [] [11,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_277_487_823_1033 : Excluded (⟨1033,9134363898853827,18014398509481984,9134363898853827,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(277,1),(191,1),(139,1),(3,1)] [] [11,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_277_487_823 : Excluded (⟨823,4571603229145623,9007199254740992,4571603229145623,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(191,1),(139,1),(47,1),(11,1),(3,1)] [1033] [3,5,7,0,11,7,5,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w191_277_487_823_1033

theorem w191_277_487 : Excluded (⟨487,572144754072903,1125899906842624,572144754072903,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(191,1),(139,1),(103,1),(47,1),(11,1),(3,1)] [751,563,1033,823,617] [7,3,13,19,17,5,0,0,7,0,0,0,5,3,11,7,7,5,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w191_277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,2284521252078329,4503599627370496,2284521252078329,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w191_277_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,1142437906999939,2251799813685248,1142437906999939,false⟩ : State) rfl (by decide +kernel)

theorem w191_277_823_1033 : Excluded (⟨1033,1144140036612081,2251799813685248,1144140036612081,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(277,1),(191,1),(139,1),(61,1),(3,1)] [] [11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime277 | exact prime191 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_277_823 : Excluded (⟨823,572623813096269,1125899906842624,572623813096269,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(191,1),(139,1),(61,1),(47,1),(11,1),(3,1)] [1033] [3,5,7,0,3,11,7,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime191 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w191_277_823_1033

theorem w191_277 : Excluded (⟨277,71664948662109,140737488355328,71664948662109,false⟩ : State) := by
  apply split _ [(277,1),(191,1),(139,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [383,751,281,563,1033,487,823,617] [7,3,0,13,3,19,17,5,3,0,0,0,0,0,3,5,17,3,0,0,3,7,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime191 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,9149225112529249,18014398509481984,9149225112529249,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w191_277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,142821635276969,281474976710656,142821635276969,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,286151532601187,562949953421312,286151532601187,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w191_277_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w191_277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,143097971924017,281474976710656,143097971924017,false⟩ : State) rfl (by decide +kernel)

theorem w191 : Excluded (⟨191,35961833444163,70368744177664,35961833444163,false⟩ : State) := by
  apply split _ [(191,1),(139,2),(103,1),(61,1),(47,1),(11,1),(3,1)] [383,263,751,281,563,487,823,617,277] [3,7,0,13,3,19,0,17,3,0,0,0,3,0,5,17,5,3,0,0,0,3,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime191 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,4591127403038143,9007199254740992,4591127403038143,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 263 3 33 (by decide) (by decide)]
    exact @no_three (⟨263,286604915024693,562949953421312,286604915024693,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w191_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,71668618424183,140737488355328,71668618424183,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,143592285312509,281474976710656,143592285312509,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w191_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,71807285550319,140737488355328,71807285550319,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w191_277

theorem w383_751_823 : Excluded (⟨823,9206868104285907,18014398509481984,9206868104285907,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(383,1),(139,2),(61,1),(11,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime383 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w383_751 : Excluded (⟨751,1152256883039427,2251799813685248,1152256883039427,false⟩ : State) := by
  apply split _ [(751,1),(383,1),(139,2),(103,1),(61,1),(11,1),(3,1)] [823] [13,0,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime383 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w383_751_823

theorem w383_487_751_823 : Excluded (⟨823,73504012570282569,144115188075855872,73504012570282569,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(383,1),(139,2),(11,1),(3,1)] [] [7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime383 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w383_487_751 : Excluded (⟨751,9199165607216409,18014398509481984,9199165607216409,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(383,1),(139,2),(103,1),(11,1),(3,1)] [823] [13,0,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime383 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w383_487_751_823

theorem w383_487_823 : Excluded (⟨823,4600117963785993,9007199254740992,4600117963785993,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(383,1),(139,2),(47,1),(11,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime383 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w383_487 : Excluded (⟨487,575713426816473,1125899906842624,575713426816473,false⟩ : State) := by
  apply split _ [(487,1),(383,1),(139,2),(103,1),(47,1),(11,1),(3,1)] [751,563,823,617] [7,13,19,17,0,0,0,0,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime383 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w383_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,2298770633316839,4503599627370496,2298770633316839,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w383_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,1149563703384349,2251799813685248,1149563703384349,false⟩ : State) rfl (by decide +kernel)

theorem w383_823 : Excluded (⟨823,576195473903379,1125899906842624,576195473903379,false⟩ : State) := by
  apply split _ [(823,1),(383,1),(139,2),(61,1),(47,1),(11,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime383 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w383 : Excluded (⟨383,72111948738819,140737488355328,72111948738819,false⟩ : State) := by
  apply split _ [(383,1),(139,2),(103,1),(61,1),(47,1),(11,1),(3,1)] [751,563,487,823,617] [7,13,19,17,0,0,0,17,3,0,0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime383 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w383_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,287936362694717,562949953421312,287936362694717,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w383_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w383_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,143990525475247,281474976710656,143990525475247,false⟩ : State) rfl (by decide +kernel)

theorem w131_751_823 : Excluded (⟨823,286280494104309,562949953421312,286280494104309,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(139,2),(131,1),(61,1),(3,1)] [] [3,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime139 | exact prime131 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_751 : Excluded (⟨751,35828543004549,70368744177664,35828543004549,false⟩ : State) := by
  apply split _ [(751,1),(139,2),(131,1),(103,1),(61,1),(3,1)] [823] [13,3,0,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime139 | exact prime131 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_751_823

theorem w131_487_751_823 : Excluded (⟨823,2285550829980303,4503599627370496,2285550829980303,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(139,2),(131,1),(3,1)] [] [3,3,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime139 | exact prime131 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_487_751 : Excluded (⟨751,286040990872383,562949953421312,286040990872383,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(139,2),(131,1),(103,1),(3,1)] [823] [3,13,0,3,5,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime139 | exact prime131 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_487_751_823

theorem w131_487_823 : Excluded (⟨823,143037135830991,281474976710656,143037135830991,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(139,2),(131,1),(47,1),(3,1)] [] [3,3,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime139 | exact prime131 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_487_523_751_823 : Excluded (⟨823,9124756367020599,18014398509481984,9124756367020599,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(487,1),(139,2),(3,1)] [] [3,11,7,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_487_523_751 : Excluded (⟨751,1141980444475239,2251799813685248,1141980444475239,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(487,1),(139,2),(103,1),(3,1)] [823] [3,13,0,5,11,7,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime487 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_487_523_751_823

theorem w131_487_523_823 : Excluded (⟨823,571056656790903,1125899906842624,571056656790903,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(487,1),(139,2),(47,1),(3,1)] [] [3,7,11,7,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime487 | exact prime139 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w131_487_523 : Excluded (⟨523,71468816098983,140737488355328,71468816098983,false⟩ : State) := by
  apply split _ [(523,1),(487,1),(139,2),(103,1),(47,1),(3,1)] [751,563,823,617] [3,13,0,0,7,0,0,3,11,7,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime487 | exact prime139 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w131_487_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,285368393359769,562949953421312,285368393359769,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w131_487_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,142706341530979,281474976710656,142706341530979,false⟩ : State) rfl (by decide +kernel)

end Core3139HighClosure.Astra47103
