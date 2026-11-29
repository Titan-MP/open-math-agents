import HighAstra47103W013

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w263_277_751_823 : Excluded (⟨823,1145357805260751,2251799813685248,1145357805260751,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(263,1),(139,1),(61,1),(3,1)] [1051] [3,3,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime263 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w263_277_751_823_1051

theorem w263_277_751 : Excluded (⟨751,143343686442111,281474976710656,143343686442111,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(263,1),(139,1),(103,1),(61,1),(3,1)] [823] [13,3,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime263 | exact prime139 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w263_277_751_823

theorem w263_277_487_751_823_1051 : Excluded (⟨1051,36541575950336409,72057594037927936,36541575950336409,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(751,1),(487,1),(277,1),(139,1),(3,1)] [] [11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w263_277_487_751_823 : Excluded (⟨823,9144086084622717,18014398509481984,9144086084622717,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(263,1),(139,1),(3,1)] [1051] [3,11,7,0,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w263_277_487_751_823_1051

theorem w263_277_487_751_1051 : Excluded (⟨1051,4573247050892649,9007199254740992,4573247050892649,false⟩ : State) := by
  apply split _ [(1051,1),(751,1),(487,1),(277,1),(139,1),(103,1),(3,1)] [] [11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w263_277_487_751 : Excluded (⟨751,1144399595037837,2251799813685248,1144399595037837,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(263,1),(139,1),(103,1),(3,1)] [823,1051] [3,13,0,11,7,0,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w263_277_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w263_277_487_751_1051

theorem w263_277_487_823_1051 : Excluded (⟨1051,2286889573456473,4503599627370496,2286889573456473,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(487,1),(277,1),(139,1),(47,1),(3,1)] [] [7,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w263_277_487_823 : Excluded (⟨823,572266372805949,1125899906842624,572266372805949,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(263,1),(139,1),(47,1),(3,1)] [1051] [3,7,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w263_277_487_823_1051

theorem w263_277_487 : Excluded (⟨487,71620214336589,140737488355328,71620214336589,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(263,1),(139,1),(103,1),(47,1),(3,1)] [751,563,823,617] [7,3,13,0,0,0,0,3,7,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w263_277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,285972912563827,562949953421312,285972912563827,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w263_277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,143008648044257,281474976710656,143008648044257,false⟩ : State) rfl (by decide +kernel)

theorem w263_277_823 : Excluded (⟨823,71680182220047,140737488355328,71680182220047,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(263,1),(139,1),(61,1),(47,1),(3,1)] [] [3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime263 | exact prime139 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w263_277 : Excluded (⟨277,8970909803967,17592186044416,8970909803967,false⟩ : State) := by
  apply split _ [(277,1),(263,1),(139,1),(103,1),(61,1),(47,1),(3,1)] [383,751,281,563,487,823,617] [7,0,13,3,0,0,0,0,5,17,3,0,0,3,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime263 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,1145286151639787,2251799813685248,1145286151639787,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w263_277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,17878196134147,35184372088832,17878196134147,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,35820015742081,70368744177664,35820015742081,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w263_277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w263_277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,17912787537371,35184372088832,17912787537371,false⟩ : State) rfl (by decide +kernel)

theorem w263 : Excluded (⟨263,4501647879969,8796093022208,4501647879969,false⟩ : State) := by
  apply split _ [(263,1),(139,2),(103,1),(61,1),(47,1),(3,1)] [383,751,281,563,487,617,277] [7,0,13,3,0,0,0,0,5,17,3,0,0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime263 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,574710379342709,1125899906842624,574710379342709,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w263_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,8971369179229,17592186044416,8971369179229,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,17974664939167,35184372088832,17974664939167,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w263_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,8988727320197,17592186044416,8988727320197,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w263_277

theorem w281_487_823 : Excluded (⟨823,71808963270033,140737488355328,71808963270033,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(281,1),(139,2),(11,1),(3,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime281 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w281_487 : Excluded (⟨487,8987026994913,17592186044416,8987026994913,false⟩ : State) := by
  apply split _ [(487,1),(281,1),(139,2),(103,1),(11,1),(3,1)] [823,617] [7,13,19,17,0,0,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime281 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w281_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,17944969760069,35184372088832,17944969760069,false⟩ : State) rfl (by decide +kernel)

theorem w281 : Excluded (⟨281,1125685106139,2199023255552,1125685106139,false⟩ : State) := by
  apply split _ [(281,1),(139,2),(103,1),(61,1),(11,1),(3,1)] [383,487,617] [7,0,13,3,19,17,0,5,17,3,0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime281 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,143712465217079,281474976710656,143712465217079,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w281_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,2247727218407,4398046511104,2247727218407,false⟩ : State) rfl (by decide +kernel)

theorem w563 : Excluded (⟨563,2255376209097,4398046511104,2255376209097,false⟩ : State) := by
  apply split _ [(563,1),(139,2),(103,1),(61,1),(11,1),(3,1)] [617] [19,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,4503453466061,8796093022208,4503453466061,false⟩ : State) rfl (by decide +kernel)

theorem w487_751_823 : Excluded (⟨823,575749445720229,1125899906842624,575749445720229,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(139,2),(11,1),(3,2)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w487_751 : Excluded (⟨751,72056127471669,140737488355328,72056127471669,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(139,2),(103,1),(11,1),(3,2)] [823] [13,7,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w487_751_823

theorem w487_563 : Excluded (⟨563,18006036292299,35184372088832,18006036292299,false⟩ : State) := by
  apply split _ [(563,1),(487,1),(139,2),(103,1),(11,1),(3,1)] [617] [13,19,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime487 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,35953800622487,70368744177664,35953800622487,false⟩ : State) rfl (by decide +kernel)

theorem w487_617_751 : Excluded (⟨751,143879063592297,281474976710656,143879063592297,false⟩ : State) := by
  apply split _ [(751,1),(617,1),(487,1),(139,2),(11,1),(3,1)] [] [13] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime617 | exact prime487 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w487_617 : Excluded (⟨617,9004415431209,17592186044416,9004415431209,false⟩ : State) := by
  apply split _ [(617,1),(487,1),(139,2),(47,1),(11,1),(3,1)] [751] [13,19,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime487 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w487_617_751

theorem w487 : Excluded (⟨487,4509504648693,8796093022208,4509504648693,false⟩ : State) := by
  apply split _ [(487,1),(139,2),(103,1),(47,1),(11,1),(3,2)] [751,563,617] [7,13,5,19,17,7,0,0,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w487_563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w487_617

theorem w617 : Excluded (⟨617,1127863123827,2199023255552,1127863123827,false⟩ : State) := by
  apply split _ [(617,1),(139,2),(61,1),(47,1),(11,1),(3,1)] [] [19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_383_751_823 : Excluded (⟨823,18347499747389901,36028797018963968,18347499747389901,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(383,1),(277,1),(139,1),(61,1),(11,1),(3,1)] [] [3,5,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime383 | exact prime277 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_383_751 : Excluded (⟨751,2296224148215261,4503599627370496,2296224148215261,false⟩ : State) := by
  apply split _ [(751,1),(383,1),(277,1),(139,1),(103,1),(61,1),(11,1),(3,1)] [823] [3,13,3,0,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime383 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_383_751_823

theorem w277_383_487_751_823 : Excluded (⟨823,146479219294735767,288230376151711744,146479219294735767,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(383,1),(277,1),(139,1),(11,1),(3,1)] [] [3,5,11,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_383_487_751 : Excluded (⟨751,18332150166898887,36028797018963968,18332150166898887,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(383,1),(277,1),(139,1),(103,1),(11,1),(3,1)] [823] [3,13,5,0,11,7,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w277_383_487_751_823

theorem w277_383_487_1033 : Excluded (⟨1033,2292350940855411,4503599627370496,2292350940855411,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(383,1),(277,1),(139,1),(103,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_383_487_823_1033 : Excluded (⟨1033,18316551692466051,36028797018963968,18316551692466051,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(383,1),(277,1),(139,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w277_383_487_823 : Excluded (⟨823,9167141553731799,18014398509481984,9167141553731799,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(383,1),(277,1),(139,1),(47,1),(11,1),(3,1)] [1033] [3,5,7,0,11,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w277_383_487_823_1033

end Core3139HighClosure.Astra47103
