import HighAstra47103W007

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_487_751_761_823 : Excluded (⟨823,146048442731031423,288230376151711744,146048442731031423,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(751,1),(487,1),(139,2),(11,1),(3,1)] [] [3,3,5,11,7,7,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime751 | exact prime487 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_487_751_761 : Excluded (⟨761,18278237668646703,36028797018963968,18278237668646703,false⟩ : State) := by
  apply split _ [(761,1),(751,1),(487,1),(139,2),(103,1),(11,1),(3,1)] [823] [3,13,5,0,5,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime751 | exact prime487 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_487_751_761_823

theorem w127_487_751 : Excluded (⟨751,9151128188901963,18014398509481984,9151128188901963,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(139,2),(127,1),(103,1),(11,1),(3,2)] [1151,823,761] [3,13,0,5,7,0,5,5,0,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,1170327616158462157,2305843009213693952,1170327616158462157,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_487_751_761

theorem w127_487_563_823 : Excluded (⟨823,18271931255411493,36028797018963968,18271931255411493,false⟩ : State) := by
  apply split _ [(823,1),(563,1),(487,1),(139,2),(127,1),(11,1),(3,1)] [] [3,3,5,5,11,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime563 | exact prime487 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_487_563 : Excluded (⟨563,2286766609121973,4503599627370496,2286766609121973,false⟩ : State) := by
  apply split _ [(563,1),(487,1),(139,2),(127,1),(103,1),(11,1),(3,1)] [823,617,761] [3,13,19,5,0,0,5,5,0,11,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_487_563_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,4566132679055849,9007199254740992,4566132679055849,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,4567531206146513,9007199254740992,4567531206146513,false⟩ : State) rfl (by decide +kernel)

theorem w127_487_1033 : Excluded (⟨1033,1144306430109639,2251799813685248,1144306430109639,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(139,2),(127,1),(103,1),(3,2)] [1151] [0,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,146344077895132721,288230376151711744,146344077895132721,false⟩ : State) rfl (by decide +kernel)

theorem w127_487_823_1033 : Excluded (⟨1033,9143341669710999,18014398509481984,9143341669710999,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(139,2),(127,1),(3,2)] [1151] [0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,1169331806870817761,2305843009213693952,1169331806870817761,false⟩ : State) rfl (by decide +kernel)

theorem w127_487_823 : Excluded (⟨823,4576096460058651,9007199254740992,4576096460058651,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(139,2),(127,1),(47,1),(11,1),(3,2)] [1151,1033] [3,0,5,7,5,0,5,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,585231891725278589,1152921504606846976,585231891725278589,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_487_823_1033

theorem w127_487_617_751 : Excluded (⟨751,18272641076221719,36028797018963968,18272641076221719,false⟩ : State) := by
  apply split _ [(751,1),(617,1),(487,1),(139,2),(127,1),(11,1),(3,1)] [761] [3,13,3,5,5,0,11,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime617 | exact prime487 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,36497322464579339,72057594037927936,36497322464579339,false⟩ : State) rfl (by decide +kernel)

theorem w127_487_617_1033 : Excluded (⟨1033,2284909603163907,4503599627370496,2284909603163907,false⟩ : State) := by
  apply split _ [(1033,1),(617,1),(487,1),(139,2),(127,1),(3,1)] [] [11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime617 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_487_617 : Excluded (⟨617,1143560759763543,2251799813685248,1143560759763543,false⟩ : State) := by
  apply split _ [(617,1),(487,1),(139,2),(127,1),(47,1),(11,1),(3,1)] [751,1033,761] [3,13,19,5,0,7,0,5,0,11,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime487 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_487_617_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_487_617_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,2284120047716683,4503599627370496,2284120047716683,false⟩ : State) rfl (by decide +kernel)

theorem w127_487_761_1033 : Excluded (⟨1033,2285609431268859,4503599627370496,2285609431268859,false⟩ : State) := by
  apply split _ [(1033,1),(761,1),(487,1),(139,2),(103,1),(3,1)] [] [11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime761 | exact prime487 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_487_761_823_1033 : Excluded (⟨1033,18262685067323019,36028797018963968,18262685067323019,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(761,1),(487,1),(139,2),(3,1)] [] [11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime761 | exact prime487 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_487_761_823 : Excluded (⟨823,9140182168253631,18014398509481984,9140182168253631,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(487,1),(139,2),(47,1),(11,1),(3,1)] [1033] [3,5,7,0,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime487 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_487_761_823_1033

theorem w127_487_761 : Excluded (⟨761,1143911012551791,2251799813685248,1143911012551791,false⟩ : State) := by
  apply split _ [(761,1),(487,1),(139,2),(103,1),(47,1),(11,1),(3,1)] [1033,823] [3,13,5,7,0,0,5,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime487 | exact prime139 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_487_761_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_487_761_823

theorem w127_487 : Excluded (⟨487,572707090384011,1125899906842624,572707090384011,false⟩ : State) := by
  apply split _ [(487,1),(139,2),(127,1),(103,1),(47,1),(11,1),(3,2)] [1151,751,563,1033,823,617,761] [7,3,13,5,0,19,17,5,7,0,0,7,5,0,0,0,5,3,5,0,3,11,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,73242873447999629,144115188075855872,73242873447999629,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @w127_487_563
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @w127_487_617
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_487_761

theorem w127_823_1033 : Excluded (⟨1033,1145264562325197,2251799813685248,1145264562325197,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(139,2),(127,1),(61,1),(3,2)] [1151,1097] [0,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,146466612359589083,288230376151711744,146466612359589083,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,2288443032551441,4503599627370496,2288443032551441,false⟩ : State) rfl (by decide +kernel)

theorem w127_823 : Excluded (⟨823,573186620253753,1125899906842624,573186620253753,false⟩ : State) := by
  apply split _ [(823,1),(139,2),(127,1),(61,1),(47,1),(11,1),(3,2)] [1151,1033,1097] [3,0,5,7,5,0,3,0,5,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,73304199990229967,144115188075855872,73304199990229967,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,1145329184732909,2251799813685248,1145329184732909,false⟩ : State) rfl (by decide +kernel)

theorem w127_617_751 : Excluded (⟨751,2288770237473357,4503599627370496,2288770237473357,false⟩ : State) := by
  apply split _ [(751,1),(617,1),(139,2),(127,1),(61,1),(11,1),(3,1)] [761] [3,13,5,3,5,0,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime617 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,4571533203982217,9007199254740992,4571533203982217,false⟩ : State) rfl (by decide +kernel)

theorem w127_617_1033 : Excluded (⟨1033,286200176166321,562949953421312,286200176166321,false⟩ : State) := by
  apply split _ [(1033,1),(617,1),(139,2),(127,1),(61,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime617 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_617 : Excluded (⟨617,143238616726029,281474976710656,143238616726029,false⟩ : State) := by
  apply split _ [(617,1),(139,2),(127,1),(61,1),(47,1),(11,1),(3,1)] [751,1033,761] [3,13,19,5,0,7,0,3,17,5,0,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime617 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_617_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_617_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,286101279077449,562949953421312,286101279077449,false⟩ : State) rfl (by decide +kernel)

theorem w127_761_1033 : Excluded (⟨1033,286287834306777,562949953421312,286287834306777,false⟩ : State) := by
  apply split _ [(1033,1),(761,1),(139,2),(103,1),(61,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime761 | exact prime139 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_761_823_1033 : Excluded (⟨1033,2287523180917257,4503599627370496,2287523180917257,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(761,1),(139,2),(61,1),(3,1)] [] [11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime761 | exact prime139 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_761_823 : Excluded (⟨823,1144868813682693,2251799813685248,1144868813682693,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(139,2),(61,1),(47,1),(11,1),(3,1)] [1033] [3,5,7,0,3,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime139 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_761_823_1033

theorem w127_761 : Excluded (⟨761,143282488225173,281474976710656,143282488225173,false⟩ : State) := by
  apply split _ [(761,1),(139,2),(103,1),(61,1),(47,1),(11,1),(3,1)] [1033,823] [3,13,5,0,3,0,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime139 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_761_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_761_823

theorem w127_277_383_751_823_1951 : Excluded (⟨1951,74526040080475860657,147573952589676412928,74526040080475860657,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(751,1),(383,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [2111] [23,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime751 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,4767408200299531571119,9444732965739290427392,4767408200299531571119,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_751_823_1531_1951 : Excluded (⟨1951,297909575360857813749,590295810358705651712,297909575360857813749,false⟩ : State) := by
  apply split _ [(1951,1),(1531,1),(823,1),(751,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [2111] [23,0,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1531 | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,19057185260205177115883,37778931862957161709568,19057185260205177115883,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_751_823_1531 : Excluded (⟨1531,9314445974890992639,18446744073709551616,9314445974890992639,false⟩ : State) := by
  apply split _ [(1531,1),(823,1),(751,1),(277,1),(139,1),(127,1),(61,1),(11,1),(3,1)] [2111,1951,1667] [23,5,0,0,3,3,0,5,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,595842286454390468513,1180591620717411303424,595842286454390468513,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_277_383_751_823_1531_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,37235447098664951389,73786976294838206464,37235447098664951389,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_751_823 : Excluded (⟨823,2330132467918517427,4611686018427387904,2330132467918517427,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(383,1),(277,1),(139,1),(127,1),(61,1),(11,1),(3,1)] [2111,1951,1523,1667,1531] [3,23,5,3,5,0,3,0,7,3,5,3,0,11,7,0,3,11,0,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,149057867871999705709,295147905179352825856,149057867871999705709,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_277_383_751_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9314414038424939741,18446744073709551616,9314414038424939741,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9314942024029181177,18446744073709551616,9314942024029181177,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_751_823_1531

theorem w127_277_383_751_1531_1951 : Excluded (⟨1951,37283944425477952389,73786976294838206464,37283944425477952389,false⟩ : State) := by
  apply split _ [(1951,1),(1531,1),(751,1),(277,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [] [23,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1531 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

end Core3139HighClosure.Astra47103
