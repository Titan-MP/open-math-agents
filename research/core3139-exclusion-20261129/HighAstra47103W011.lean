import HighAstra47103W001
import HighAstra47103W006
import HighAstra47103W007
import HighAstra47103W008
import HighAstra47103W009
import HighAstra47103W010

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_277_487_823 : Excluded (⟨823,9119271362850693,18014398509481984,9119271362850693,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(139,1),(127,1),(47,1),(11,1),(3,2)] [1151,1583,1033,1523,1667] [3,5,0,3,5,0,3,7,5,19,0,5,0,11,7,0,3,11,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,1166253482071238627,2305843009213693952,1166253482071238627,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1583 4 99 (by decide) (by decide)]
    exact @no_three (⟨1583,145816227953461081,288230376151711744,145816227953461081,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_487_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_487_823_1523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @w127_277_487_823_1667

theorem w127_277_487_617_751 : Excluded (⟨751,36413824302974217,72057594037927936,36413824302974217,false⟩ : State) := by
  apply split _ [(751,1),(617,1),(487,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [761,1523,1667] [3,13,5,3,5,5,0,0,11,7,0,3,11,7,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime617 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,72732074263945877,144115188075855872,72732074263945877,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145559722869894311,288230376151711744,145559722869894311,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145567973892225467,288230376151711744,145567973892225467,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_617_1033 : Excluded (⟨1033,4553381007743901,9007199254740992,4553381007743901,false⟩ : State) := by
  apply split _ [(1033,1),(617,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [1523] [5,0,11,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime617 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18201572899721683,36028797018963968,18201572899721683,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_617 : Excluded (⟨617,2278894463701449,4503599627370496,2278894463701449,false⟩ : State) := by
  apply split _ [(617,1),(487,1),(277,1),(139,1),(127,1),(47,1),(11,1),(3,1)] [751,1033,761,1523,1667] [3,13,5,19,3,5,0,3,7,0,5,0,0,11,7,0,3,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_277_487_617_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_487_617_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,4551807577104469,9007199254740992,4551807577104469,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9109596504507367,18014398509481984,9109596504507367,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9110112880072699,18014398509481984,9110112880072699,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_761_1033 : Excluded (⟨1033,4554775629219237,9007199254740992,4554775629219237,false⟩ : State) := by
  apply split _ [(1033,1),(761,1),(487,1),(277,1),(139,1),(103,1),(3,1)] [] [5,5,11,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime761 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_487_761_823_1033 : Excluded (⟨1033,36393983911140117,72057594037927936,36393983911140117,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(761,1),(487,1),(277,1),(139,1),(3,1)] [1667] [5,11,0,3,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime761 | exact prime487 | exact prime277 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145488659903766367,288230376151711744,145488659903766367,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_761_823 : Excluded (⟨823,18214607630260833,36028797018963968,18214607630260833,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(487,1),(277,1),(139,1),(47,1),(11,1),(3,1)] [1033,1667] [3,5,3,5,3,7,0,11,7,0,3,11,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime487 | exact prime277 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_487_761_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72814750406822083,144115188075855872,72814750406822083,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_761 : Excluded (⟨761,2279592449473713,4503599627370496,2279592449473713,false⟩ : State) := by
  apply split _ [(761,1),(487,1),(277,1),(139,1),(103,1),(47,1),(11,1),(3,1)] [1033,823] [3,13,5,3,5,3,7,0,0,5,11,7,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_487_761_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_487_761_823

theorem w127_277_487_1523 : Excluded (⟨1523,4562180421220059,9007199254740992,4562180421220059,false⟩ : State) := by
  apply split _ [(1523,1),(487,1),(277,1),(139,1),(103,1),(47,1),(11,1),(3,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_487 : Excluded (⟨487,1141293985873173,2251799813685248,1141293985873173,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(139,1),(127,1),(103,1),(47,1),(11,1),(3,2)] [1151,1583,751,563,1033,823,617,761,1523] [7,3,13,5,5,0,19,3,17,5,7,0,0,3,0,7,5,0,0,0,5,3,5,0,0,3,11,7,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,145958819748891347,288230376151711744,145958819748891347,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1583 4 99 (by decide) (by decide)]
    exact @no_three (⟨1583,18249175551891241,36028797018963968,18249175551891241,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w127_277_487_563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w127_277_487_617
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_277_487_761
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_487_1523

theorem w127_277_823_1033 : Excluded (⟨1033,2282289811252371,4503599627370496,2282289811252371,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(277,1),(139,1),(127,1),(61,1),(3,2)] [1151,1097] [0,7,0,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,291879508083497669,576460752303423488,291879508083497669,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,4560422446163663,9007199254740992,4560422446163663,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_823_1523 : Excluded (⟨1523,4566000352594857,9007199254740992,4566000352594857,false⟩ : State) := by
  apply split _ [(1523,1),(823,1),(277,1),(139,1),(61,1),(47,1),(11,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime823 | exact prime277 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_823 : Excluded (⟨823,1142249595757479,2251799813685248,1142249595757479,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(139,1),(127,1),(61,1),(47,1),(11,1),(3,2)] [1151,1033,1097,1523] [3,5,0,3,5,3,7,5,0,3,7,0,3,5,0,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,146081031635206481,288230376151711744,146081031635206481,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,2282418591158387,4503599627370496,2282418591158387,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_823_1523

theorem w127_277_617_751 : Excluded (⟨751,4561074502015251,9007199254740992,4561074502015251,false⟩ : State) := by
  apply split _ [(751,1),(617,1),(277,1),(139,1),(127,1),(61,1),(11,1),(3,1)] [761,1523] [3,13,5,3,5,3,7,3,5,0,0,11,7,3,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime617 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,9110177679878231,18014398509481984,9110177679878231,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18232326683908733,36028797018963968,18232326683908733,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_617_1033 : Excluded (⟨1033,570341358259503,1125899906842624,570341358259503,false⟩ : State) := by
  apply split _ [(1033,1),(617,1),(277,1),(139,1),(127,1),(61,1),(3,1)] [] [11,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime617 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_617 : Excluded (⟨617,285446739806547,562949953421312,285446739806547,false⟩ : State) := by
  apply split _ [(617,1),(277,1),(139,1),(127,1),(61,1),(47,1),(11,1),(3,1)] [751,1033,761] [3,13,19,3,5,0,7,0,3,17,3,5,0,11,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_277_617_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_617_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,570144275571607,1125899906842624,570144275571607,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_761_1033 : Excluded (⟨1033,570516043906311,1125899906842624,570516043906311,false⟩ : State) := by
  apply split _ [(1033,1),(761,1),(277,1),(139,1),(103,1),(61,1),(3,1)] [] [5,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime761 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_761_823_1033 : Excluded (⟨1033,4558589360532951,9007199254740992,4558589360532951,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(761,1),(277,1),(139,1),(61,1),(3,1)] [] [7,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime761 | exact prime277 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_761_823 : Excluded (⟨823,2281501161079899,4503599627370496,2281501161079899,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(277,1),(139,1),(61,1),(47,1),(11,1),(3,1)] [1033] [3,5,3,5,3,7,0,3,7,3,11,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime277 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_761_823_1033

theorem w127_277_761 : Excluded (⟨761,285534167182539,562949953421312,285534167182539,false⟩ : State) := by
  apply split _ [(761,1),(277,1),(139,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [1033,823] [3,13,3,5,7,0,3,3,0,5,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_761_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_761_823

theorem w127_277 : Excluded (⟨277,142954688168919,281474976710656,142954688168919,false⟩ : State) := by
  apply split _ [(277,1),(139,1),(127,1),(103,1),(61,1),(47,1),(11,1),(3,2)] [383,1151,751,281,563,1033,487,1097,823,617,761] [7,3,0,13,7,5,0,3,19,3,17,5,5,7,3,0,0,0,7,5,0,0,3,5,17,0,3,3,0,0,5,3,5,0,3,11,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @w127_277_383
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,18282316231380641,36028797018963968,18282316231380641,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @w127_277_281
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w127_277_563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,285648985284707,562949953421312,285648985284707,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w127_277_617
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_277_761

theorem w127 : Excluded (⟨127,71735385037833,140737488355328,71735385037833,false⟩ : State) := by
  apply split _ [(139,2),(127,1),(103,1),(61,1),(47,1),(11,1),(3,2)] [191,383,1151,131,263,197,751,281,563,1033,487,1097,823,617,761,277] [3,7,3,0,0,13,11,7,5,0,5,3,19,0,0,17,5,0,5,7,11,3,0,0,0,7,5,0,3,0,3,5,17,0,5,3,0,0,11,3,5,0,0,3,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 191 6 3 (by decide) (by decide)]
    exact @w127_191
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @w127_383
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,9174158686505087,18014398509481984,9174158686505087,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 131 2 33 (by decide) (by decide)]
    exact @w127_131
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 263 3 33 (by decide) (by decide)]
    exact @w127_263
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 197 1 99 (by decide) (by decide)]
    exact @no_three (⟨197,142746170226799,281474976710656,142746170226799,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @w127_281
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w127_563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,143340104529149,281474976710656,143340104529149,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w127_617
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_761
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w127_277

theorem w191_751_823 : Excluded (⟨823,4591414642085139,9007199254740992,4591414642085139,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(191,1),(139,2),(61,1),(11,1),(3,1)] [] [3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime191 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_751 : Excluded (⟨751,574624189714179,1125899906842624,574624189714179,false⟩ : State) := by
  apply split _ [(751,1),(191,1),(139,2),(103,1),(61,1),(11,1),(3,1)] [823] [13,3,0,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime191 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_751_823

theorem w191_487_751_823 : Excluded (⟨823,36656048044187913,72057594037927936,36656048044187913,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(191,1),(139,2),(11,1),(3,1)] [] [3,5,11,7,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime191 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_487_751 : Excluded (⟨751,4587573449029593,9007199254740992,4587573449029593,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(191,1),(139,2),(103,1),(11,1),(3,1)] [823] [3,13,5,0,7,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime191 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_487_751_823

theorem w191_487_823_1033 : Excluded (⟨1033,4583669970904989,9007199254740992,4583669970904989,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(191,1),(139,2),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime191 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w191_487_823 : Excluded (⟨823,2294053605961161,4503599627370496,2294053605961161,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(191,1),(139,2),(47,1),(11,1),(3,1)] [1033] [3,5,0,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime191 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w191_487_823_1033

theorem w191_487 : Excluded (⟨487,287105129300121,562949953421312,287105129300121,false⟩ : State) := by
  apply split _ [(487,1),(191,1),(139,2),(103,1),(47,1),(11,1),(3,1)] [751,563,823,617] [7,13,19,17,0,0,0,0,3,7,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime191 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w191_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,1146384310609703,2251799813685248,1146384310609703,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w191_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,573281115786973,1125899906842624,573281115786973,false⟩ : State) rfl (by decide +kernel)

theorem w191_823 : Excluded (⟨823,287345523539283,562949953421312,287345523539283,false⟩ : State) := by
  apply split _ [(823,1),(191,1),(139,2),(61,1),(47,1),(11,1),(3,1)] [] [3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime191 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

end Core3139HighClosure.Astra47103
