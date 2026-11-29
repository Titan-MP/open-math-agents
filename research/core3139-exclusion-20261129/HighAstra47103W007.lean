import HighAstra47103W006

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_263_277_487_751_823 : Excluded (⟨823,1161298932747085059,2305843009213693952,1161298932747085059,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(263,1),(139,1),(127,1),(3,1)] [1523,1667,1051] [3,23,5,5,3,0,11,3,7,0,0,3,19,3,5,11,7,3,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4642147702293465997,9223372036854775808,4642147702293465997,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4642410841461368809,9223372036854775808,4642410841461368809,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_487_751_823_1051

theorem w127_263_277_487_751_1051 : Excluded (⟨1051,580802375463366423,1152921504606846976,580802375463366423,false⟩ : State) := by
  apply split _ [(1051,1),(751,1),(487,1),(277,1),(139,1),(127,1),(103,1),(3,1)] [1523,1667] [23,5,3,5,7,3,0,11,3,0,3,5,11,3,19,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2321685086169834809,4611686018427387904,2321685086169834809,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2321816690401515173,4611686018427387904,2321816690401515173,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_277_487_751 : Excluded (⟨751,145338748569805299,288230376151711744,145338748569805299,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(263,1),(139,1),(127,1),(103,1),(3,1)] [823,761,1523,1667,1051] [3,23,13,5,0,3,5,5,3,0,0,11,3,7,0,0,3,19,3,5,11,7,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_277_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,290296030607931319,576460752303423488,290296030607931319,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,580973527747541917,1152921504606846976,580973527747541917,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,581006460109989049,1152921504606846976,581006460109989049,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_487_751_1051

theorem w127_263_277_487_823_1051 : Excluded (⟨1051,290434975828972071,576460752303423488,290434975828972071,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(487,1),(277,1),(139,1),(127,1),(47,1),(3,1)] [1523,1667] [23,5,3,7,5,3,0,11,3,0,3,5,11,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1160977606791402793,2305843009213693952,1160977606791402793,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1161043416563300821,2305843009213693952,1161043416563300821,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_277_487_823 : Excluded (⟨823,72677829346355523,144115188075855872,72677829346355523,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(263,1),(139,1),(127,1),(47,1),(3,1)] [1523,1667,1051] [3,23,5,3,7,5,5,3,0,11,3,7,0,0,3,19,3,5,11,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,290520561927820109,576460752303423488,290520561927820109,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,290537030024879273,576460752303423488,290537030024879273,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_487_823_1051

theorem w127_263_277_487_1051 : Excluded (⟨1051,36348484216748631,72057594037927936,36348484216748631,false⟩ : State) := by
  apply split _ [(1051,1),(487,1),(277,1),(139,1),(127,1),(103,1),(47,1),(3,1)] [1523,1667] [23,5,3,7,5,3,5,3,0,11,3,0,3,5,11,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145298534021281273,288230376151711744,145298534021281273,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145306770238177381,288230376151711744,145306770238177381,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_277_487 : Excluded (⟨487,9095767220746803,18014398509481984,9095767220746803,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(263,1),(139,1),(127,1),(103,1),(47,1),(3,1)] [751,563,823,617,761,1523,1667,1051] [7,3,23,13,5,0,3,0,7,0,3,0,5,3,5,3,0,0,3,11,7,0,3,0,19,7,3,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_263_277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,36318559895606029,72057594037927936,36318559895606029,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,18162098301620639,36028797018963968,18162098301620639,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,18167661036714743,36028797018963968,18167661036714743,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36359195478208349,72057594037927936,36359195478208349,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36361256491570553,72057594037927936,36361256491570553,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_487_1051

theorem w127_263_277_823_1051_1951 : Excluded (⟨1951,1163529030477052383,2305843009213693952,1163529030477052383,false⟩ : State) := by
  apply split _ [(1951,1),(1051,1),(823,1),(277,1),(139,1),(127,1),(47,1),(3,1)] [] [23,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1051 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_263_277_823_1051 : Excluded (⟨1051,36378918943670013,72057594037927936,36378918943670013,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(277,1),(139,1),(127,1),(61,1),(47,1),(3,1)] [1951,1523,1667] [23,5,3,7,0,7,3,0,11,0,3,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_263_277_823_1051_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145420193047793779,288230376151711744,145420193047793779,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145428436160906263,288230376151711744,145428436160906263,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_277_823 : Excluded (⟨823,9103383141945969,18014398509481984,9103383141945969,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(263,1),(139,1),(127,1),(61,1),(47,1),(3,1)] [1523,1667,1051] [3,5,3,7,3,7,5,0,11,7,0,0,19,3,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36389639173710527,72057594037927936,36389639173710527,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36391701912767219,72057594037927936,36391701912767219,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_823_1051

theorem w127_263_277_1051 : Excluded (⟨1051,4552890220167693,9007199254740992,4552890220167693,false⟩ : State) := by
  apply split _ [(1051,1),(277,1),(139,1),(127,1),(103,1),(61,1),(47,1),(3,1)] [1523,1667] [5,3,7,7,3,5,0,11,0,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18199611037573219,36028797018963968,18199611037573219,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18200642678703943,36028797018963968,18200642678703943,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_277 : Excluded (⟨277,1139305545103809,2251799813685248,1139305545103809,false⟩ : State) := by
  apply split _ [(277,1),(263,1),(139,1),(127,1),(103,1),(61,1),(47,1),(3,1)] [383,751,281,563,487,823,617,761,1523,1667,1051] [7,3,0,13,5,3,0,3,0,0,7,0,3,5,17,7,3,0,3,0,5,3,5,0,0,3,11,7,0,3,0,19,7,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,145451341258252949,288230376151711744,145451341258252949,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_263_277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,2270530909036669,4503599627370496,2270530909036669,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,4549141999244287,9007199254740992,4549141999244287,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_263_277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,2274924017246117,4503599627370496,2274924017246117,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,2275620786939629,4503599627370496,2275620786939629,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4554231877147247,9007199254740992,4554231877147247,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4554490032825059,9007199254740992,4554490032825059,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_1051

theorem w127_263_1051 : Excluded (⟨1051,2284663323477651,4503599627370496,2284663323477651,false⟩ : State) := by
  apply split _ [(1051,1),(139,2),(127,1),(103,1),(61,1),(47,1),(3,1)] [] [7,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_263 : Excluded (⟨263,571709280756063,1125899906842624,571709280756063,false⟩ : State) := by
  apply split _ [(263,1),(139,2),(127,1),(103,1),(61,1),(47,1),(3,1)] [383,751,281,563,487,823,617,761,277,1051] [7,3,0,13,3,0,0,0,7,0,3,5,17,3,0,0,5,3,5,0,0,3,11,7,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,72988218176524043,144115188075855872,72988218176524043,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_263_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,1139363885762083,2251799813685248,1139363885762083,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,2282782447274209,4503599627370496,2282782447274209,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_263_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,1141568369665019,2251799813685248,1141568369665019,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,1141918012218803,2251799813685248,1141918012218803,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w127_263_277
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_1051

theorem w127_751_823 : Excluded (⟨823,9158790464054649,18014398509481984,9158790464054649,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(139,2),(127,1),(61,1),(11,1),(3,2)] [1151,1097] [3,0,5,3,0,5,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,1171307536014100111,2305843009213693952,1171307536014100111,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,18300898249668397,36028797018963968,18300898249668397,false⟩ : State) rfl (by decide +kernel)

theorem w127_751_761_823 : Excluded (⟨823,18293542107993669,36028797018963968,18293542107993669,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(751,1),(139,2),(61,1),(11,1),(3,1)] [] [3,5,3,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime751 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_751_761 : Excluded (⟨761,2289471248023509,4503599627370496,2289471248023509,false⟩ : State) := by
  apply split _ [(761,1),(751,1),(139,2),(103,1),(61,1),(11,1),(3,1)] [823] [3,13,5,3,0,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime751 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_751_761_823

theorem w127_751 : Excluded (⟨751,1146239875817289,2251799813685248,1146239875817289,false⟩ : State) := by
  apply split _ [(751,1),(139,2),(127,1),(103,1),(61,1),(11,1),(3,2)] [1151,1097,823,761] [3,13,0,5,7,3,0,0,5,5,0,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,146591344118411071,288230376151711744,146591344118411071,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,2290391883008317,4503599627370496,2290391883008317,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_751_761

theorem w127_281_487_823_1123 : Excluded (⟨1123,36446498756353653,72057594037927936,36446498756353653,false⟩ : State) := by
  apply split _ [(1123,1),(823,1),(487,1),(139,2),(127,1),(11,1),(3,1)] [1523,1667] [5,3,0,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime823 | exact prime487 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145690334923691899,288230376151711744,145690334923691899,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145698593349739903,288230376151711744,145698593349739903,false⟩ : State) rfl (by decide +kernel)

theorem w127_281_487_823 : Excluded (⟨823,9119738335294191,18014398509481984,9119738335294191,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(281,1),(139,2),(127,1),(11,1),(3,1)] [1523,1123] [3,5,3,5,5,0,11,7,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime281 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36455017020086753,72057594037927936,36455017020086753,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_281_487_823_1123

theorem w127_281_487_1123 : Excluded (⟨1123,4561347961001733,9007199254740992,4561347961001733,false⟩ : State) := by
  apply split _ [(1123,1),(487,1),(139,2),(127,1),(103,1),(11,1),(3,1)] [1523] [5,3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18233419802114539,36028797018963968,18233419802114539,false⟩ : State) rfl (by decide +kernel)

theorem w127_281_487 : Excluded (⟨487,1141352428353951,2251799813685248,1141352428353951,false⟩ : State) := by
  apply split _ [(487,1),(281,1),(139,2),(127,1),(103,1),(11,1),(3,1)] [823,617,761,1123] [7,3,13,19,3,17,5,0,0,5,3,5,0,3,11,7,3,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime281 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_281_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,2279011159528763,4503599627370496,2279011159528763,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,2279709181042931,4503599627370496,2279709181042931,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_281_487_1123

theorem w127_281_823_1123 : Excluded (⟨1123,4565167195354359,9007199254740992,4565167195354359,false⟩ : State) := by
  apply split _ [(1123,1),(823,1),(139,2),(127,1),(61,1),(11,1),(3,1)] [] [3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime823 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_281_823 : Excluded (⟨823,1142308087172373,2251799813685248,1142308087172373,false⟩ : State) := by
  apply split _ [(823,1),(281,1),(139,2),(127,1),(61,1),(11,1),(3,1)] [1123] [3,5,3,3,5,11,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime281 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_281_823_1123

theorem w127_281_1123 : Excluded (⟨1123,571339272322599,1125899906842624,571339272322599,false⟩ : State) := by
  apply split _ [(1123,1),(139,2),(127,1),(103,1),(61,1),(11,1),(3,1)] [] [3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_281 : Excluded (⟨281,142962008479653,281474976710656,142962008479653,false⟩ : State) := by
  apply split _ [(281,1),(139,2),(127,1),(103,1),(61,1),(11,1),(3,1)] [383,487,823,617,761,1123] [7,3,0,13,3,19,17,5,0,3,5,17,3,0,0,5,3,5,0,3,11,7,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime281 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,18251483082569033,36028797018963968,18251483082569033,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_281_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_281_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,285461356737689,562949953421312,285461356737689,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,285548788590593,562949953421312,285548788590593,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_281_1123

theorem w127_563_823 : Excluded (⟨823,2288681327679879,4503599627370496,2288681327679879,false⟩ : State) := by
  apply split _ [(823,1),(563,1),(139,2),(127,1),(61,1),(11,1),(3,1)] [] [3,5,3,5,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime563 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_563 : Excluded (⟨563,286432778555319,562949953421312,286432778555319,false⟩ : State) := by
  apply split _ [(563,1),(139,2),(127,1),(103,1),(61,1),(11,1),(3,1)] [823,617,761] [3,13,19,5,3,17,0,0,5,0,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_563_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,571938590189747,1125899906842624,571938590189747,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,572113765040939,1125899906842624,572113765040939,false⟩ : State) rfl (by decide +kernel)

theorem w127_1033 : Excluded (⟨1033,143332016913117,281474976710656,143332016913117,false⟩ : State) := by
  apply split _ [(1033,1),(139,2),(127,1),(103,1),(61,1),(3,2)] [1097] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,286402955471201,562949953421312,286402955471201,false⟩ : State) rfl (by decide +kernel)

theorem w127_487_751_823 : Excluded (⟨823,73120179606469083,144115188075855872,73120179606469083,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(139,2),(127,1),(11,1),(3,2)] [1151] [3,0,3,5,5,11,7,7,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,9351258525227323837,18446744073709551616,9351258525227323837,false⟩ : State) rfl (by decide +kernel)

end Core3139HighClosure.Astra47103
