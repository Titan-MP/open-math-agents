import HighAstra47103W001
import HighAstra47103W002
import HighAstra47103W005

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_131_277_523_751 : Excluded (⟨751,36201638772515037,72057594037927936,36201638772515037,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(277,1),(139,1),(127,1),(103,1),(61,1),(3,1)] [1951,2927,823,761,1523,1667,3323,3137] [3,23,3,13,5,37,3,0,3,7,0,0,3,5,5,7,5,3,17,0,0,11,11,3,7,0,5,3,5,11,0,5,3,47,0,19,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_523_751_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2927 4 183 (by decide) (by decide)]
    exact @no_three (⟨2927,579028397197549253,1152921504606846976,579028397197549253,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_523_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,72308260120430297,144115188075855872,72308260120430297,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,144711537665460371,288230376151711744,144711537665460371,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,144719740608591287,288230376151711744,144719740608591287,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,144762991144485521,288230376151711744,144762991144485521,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,72380204480165501,144115188075855872,72380204480165501,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_1951 : Excluded (⟨1951,72462545469937599,144115188075855872,72462545469937599,false⟩ : State) := by
  apply split _ [(1951,1),(523,1),(277,1),(139,1),(127,1),(103,1),(47,1),(3,1)] [3323,3137] [23,37,31,5,5,7,3,11,3,5,5,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,289762982667391867,576460752303423488,289762982667391867,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,144878907035815327,288230376151711744,144878907035815327,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_823_1951_4447 : Excluded (⟨4447,18523733559898071507,36893488147419103232,18523733559898071507,false⟩ : State) := by
  apply split _ [(4447,1),(1951,1),(823,1),(523,1),(277,1),(127,1),(47,1),(3,1)] [] [13] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime1951 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_523_823_1951 : Excluded (⟨1951,578996843900569359,1152921504606846976,578996843900569359,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(523,1),(277,1),(139,1),(127,1),(47,1),(3,1)] [4447,3323,3137] [23,3,37,31,5,13,3,17,11,3,0,5,5,3,0,3,47,0,3,47] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_523_823_1951_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,2315290628497703947,4611686018427387904,2315290628497703947,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,1157624664956077807,2305843009213693952,1157624664956077807,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_823 : Excluded (⟨823,18102925411550349,36028797018963968,18102925411550349,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(277,1),(139,1),(127,1),(61,1),(47,1),(3,1)] [1951,2927,1523,1667,3323,3137] [3,23,5,37,3,31,7,5,3,0,3,7,0,5,3,17,0,11,11,3,7,0,5,3,5,11,0,5,3,0,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_523_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2927 4 183 (by decide) (by decide)]
    exact @no_three (⟨2927,289547883495124981,576460752303423488,289547883495124981,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72364187406276067,144115188075855872,72364187406276067,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72368289355046599,144115188075855872,72368289355046599,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,72389917139087617,144115188075855872,72389917139087617,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,36194312948396077,72057594037927936,36194312948396077,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523 : Excluded (⟨523,2265615209464989,4503599627370496,2265615209464989,false⟩ : State) := by
  apply split _ [(523,1),(277,1),(139,1),(127,1),(103,1),(61,1),(47,1),(3,1)] [751,563,1951,2927,823,617,761,1523,1667,3137] [3,23,13,5,37,0,3,31,0,7,5,3,0,17,7,0,0,3,0,5,7,5,3,0,0,11,3,11,3,7,0,7,3,5,11,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_277_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,9046392644885027,18014398509481984,9046392644885027,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_523_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2927 4 183 (by decide) (by decide)]
    exact @no_three (⟨2927,36237462940459141,72057594037927936,36237462940459141,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,4523898330873457,9007199254740992,4523898330873457,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,4525283922317209,9007199254740992,4525283922317209,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9056514341247187,18014398509481984,9056514341247187,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9057027707861239,18014398509481984,9057027707861239,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,4529786432180797,9007199254740992,4529786432180797,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277 : Excluded (⟨277,567486792428133,1125899906842624,567486792428133,false⟩ : State) := by
  apply split _ [(277,1),(139,1),(131,1),(127,1),(103,1),(61,1),(47,1),(3,1)] [383,751,281,563,487,1951,823,617,761,1523,523,1571,1667] [7,3,23,0,13,5,3,0,3,0,0,7,5,0,3,0,5,17,7,3,0,3,0,5,7,3,5,3,0,0,0,3,5,5,0,3,11,3,7,0,7,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,72449147166658313,144115188075855872,72449147166658313,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,1130948855831953,2251799813685248,1130948855831953,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,2265922440688219,4503599627370496,2265922440688219,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_131_277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,1133137058019929,2251799813685248,1133137058019929,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,1133484118209473,2251799813685248,1133484118209473,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2268457703065739,4503599627370496,2268457703065739,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w127_131_277_523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,2268503182963351,4503599627370496,2268503182963351,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2268586290114383,4503599627370496,2268586290114383,false⟩ : State) rfl (by decide +kernel)

theorem w127_131 : Excluded (⟨131,284767740604731,562949953421312,284767740604731,false⟩ : State) := by
  apply split _ [(139,2),(131,1),(127,1),(103,1),(61,1),(47,1),(3,1)] [191,383,751,281,563,487,823,617,761,1523,523,1571,277,1667] [3,7,3,0,0,13,5,11,3,0,3,0,0,7,3,0,3,5,17,7,5,3,0,3,0,5,11,3,5,0,0,3,0,3,5,0,0,3,11,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 191 6 3 (by decide) (by decide)]
    exact @no_three (⟨191,18130212818501207,36028797018963968,18130212818501207,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,36355348217203991,72057594037927936,36355348217203991,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,567515851843471,1125899906842624,567515851843471,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,1137051333052933,2251799813685248,1137051333052933,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_131_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,568613902760903,1125899906842624,568613902760903,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,568788059318111,1125899906842624,568788059318111,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1138323540527573,2251799813685248,1138323540527573,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w127_131_523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,1138346362570057,2251799813685248,1138346362570057,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w127_131_277
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1138388066158481,2251799813685248,1138388066158481,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_751_823_1051 : Excluded (⟨1051,291693599324892003,576460752303423488,291693599324892003,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(751,1),(139,2),(127,1),(61,1),(3,1)] [1523,1667] [5,7,0,11,0,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime751 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1166008797301339949,2305843009213693952,1166008797301339949,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1166074892265215753,2305843009213693952,1166074892265215753,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_751_823 : Excluded (⟨823,72992784607465839,144115188075855872,72992784607465839,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(263,1),(139,2),(127,1),(61,1),(3,1)] [1523,1051] [3,5,3,7,5,0,11,7,0,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime263 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,291779556318032737,576460752303423488,291779556318032737,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_751_823_1051

theorem w127_263_751_1051 : Excluded (⟨1051,36506003317696083,72057594037927936,36506003317696083,false⟩ : State) := by
  apply split _ [(1051,1),(751,1),(139,2),(127,1),(103,1),(61,1),(3,1)] [1523] [7,5,0,11,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime751 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145928196989110589,288230376151711744,145928196989110589,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_751 : Excluded (⟨751,9135184464846879,18014398509481984,9135184464846879,false⟩ : State) := by
  apply split _ [(751,1),(263,1),(139,2),(127,1),(103,1),(61,1),(3,1)] [823,761,1051] [3,13,3,0,5,5,0,11,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,18246392067581299,36028797018963968,18246392067581299,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_751_1051

theorem w127_263_487_751_823_1051 : Excluded (⟨1051,2328766932315121401,4611686018427387904,2328766932315121401,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(751,1),(487,1),(139,2),(127,1),(3,1)] [1523,1667] [5,3,0,11,0,3,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime751 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9308955480094304183,18446744073709551616,9308955480094304183,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9309483156281312651,18446744073709551616,9309483156281312651,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_487_751_823 : Excluded (⟨823,582745673833374813,1152921504606846976,582745673833374813,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(263,1),(139,2),(127,1),(3,1)] [1523,1667,1051] [3,5,5,0,11,7,0,0,19,7,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime263 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2329453179129212179,4611686018427387904,2329453179129212179,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2329585223693611063,4611686018427387904,2329585223693611063,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_487_751_823_1051

theorem w127_263_487_751_1051 : Excluded (⟨1051,291449567470786761,576460752303423488,291449567470786761,false⟩ : State) := by
  apply split _ [(1051,1),(751,1),(487,1),(139,2),(127,1),(103,1),(3,1)] [1523,1667] [5,3,5,0,11,0,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime751 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1165033310388473063,2305843009213693952,1165033310388473063,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1165099350057078011,2305843009213693952,1165099350057078011,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_487_751 : Excluded (⟨751,72931718596400493,144115188075855872,72931718596400493,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(263,1),(139,2),(127,1),(103,1),(3,1)] [823,761,1523,1667,1051] [3,13,5,0,3,5,5,0,0,11,7,0,0,19,7,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,145672015359214633,288230376151711744,145672015359214633,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,291535452552015619,576460752303423488,291535452552015619,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,291551978177936743,576460752303423488,291551978177936743,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_487_751_1051

theorem w127_263_487_823_1051 : Excluded (⟨1051,145741738773383097,288230376151711744,145741738773383097,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(487,1),(139,2),(127,1),(47,1),(3,1)] [1523,1667] [5,3,7,0,11,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime487 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,582584430844783351,1152921504606846976,582584430844783351,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,582617454520934347,1152921504606846976,582617454520934347,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_487_823 : Excluded (⟨823,36470102090770461,72057594037927936,36470102090770461,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(263,1),(139,2),(127,1),(47,1),(3,1)] [1523,1051] [3,5,3,7,5,0,11,7,0,19,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime263 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145784686310350163,288230376151711744,145784686310350163,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_487_823_1051

theorem w127_263_487_1051 : Excluded (⟨1051,18239853090715017,36028797018963968,18239853090715017,false⟩ : State) := by
  apply split _ [(1051,1),(487,1),(139,2),(127,1),(103,1),(47,1),(3,1)] [1523] [5,3,7,5,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72911538732700711,144115188075855872,72911538732700711,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_487 : Excluded (⟨487,4564301962757421,9007199254740992,4564301962757421,false⟩ : State) := by
  apply split _ [(487,1),(263,1),(139,2),(127,1),(103,1),(47,1),(3,1)] [751,563,823,617,761,1051] [7,3,13,0,3,0,7,0,0,5,3,5,0,3,11,7,3,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_263_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,18224836915123603,36028797018963968,18224836915123603,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,9113832721751873,18014398509481984,9113832721751873,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,9116624130337001,18014398509481984,9116624130337001,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_487_1051

theorem w127_263_823_1051 : Excluded (⟨1051,18255125390505891,36028797018963968,18255125390505891,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(139,2),(127,1),(61,1),(47,1),(3,1)] [] [3,7,7,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_263_823 : Excluded (⟨823,4568123670507183,9007199254740992,4568123670507183,false⟩ : State) := by
  apply split _ [(823,1),(263,1),(139,2),(127,1),(61,1),(47,1),(3,1)] [1051] [3,7,3,5,11,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime263 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_823_1051

theorem w127_263_277_751_823_1951 : Excluded (⟨1951,4652349523181854107,9223372036854775808,4652349523181854107,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(751,1),(277,1),(263,1),(139,1),(127,1),(3,1)] [] [23,3,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime751 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_263_277_751_823_1051_1951 : Excluded (⟨1951,18591708550814177439,36893488147419103232,18591708550814177439,false⟩ : State) := by
  apply split _ [(1951,1),(1051,1),(823,1),(751,1),(277,1),(139,1),(127,1),(3,1)] [] [23,3,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1051 | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_263_277_751_823_1051 : Excluded (⟨1051,581288683546727229,1152921504606846976,581288683546727229,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(751,1),(277,1),(139,1),(127,1),(61,1),(3,1)] [1951,1523,1667] [23,5,0,7,3,0,11,3,0,3,5,11,19,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_263_277_751_823_1051_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2323629042104109107,4611686018427387904,2323629042104109107,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2323760756528523479,4611686018427387904,2323760756528523479,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_277_751_823 : Excluded (⟨823,145460441268115377,288230376151711744,145460441268115377,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(263,1),(139,1),(127,1),(61,1),(3,1)] [1951,1523,1667,1051] [3,23,5,3,0,7,5,3,0,11,7,0,0,3,19,3,11,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_263_277_751_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,581459979137374591,1152921504606846976,581459979137374591,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,581492939074216627,1152921504606846976,581492939074216627,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_751_823_1051

theorem w127_263_277_751_1051_1951 : Excluded (⟨1951,2326787339895334479,4611686018427387904,2326787339895334479,false⟩ : State) := by
  apply split _ [(1951,1),(1051,1),(751,1),(277,1),(139,1),(127,1),(103,1),(3,1)] [] [23,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1051 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_263_277_751_1051 : Excluded (⟨1051,72749373517998669,144115188075855872,72749373517998669,false⟩ : State) := by
  apply split _ [(1051,1),(751,1),(277,1),(139,1),(127,1),(103,1),(61,1),(3,1)] [1951,1523,1667] [23,5,0,7,3,5,3,0,11,0,3,11,19,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_263_277_751_1051_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,290806550834414627,576460752303423488,290806550834414627,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,290823035142694919,576460752303423488,290823035142694919,false⟩ : State) rfl (by decide +kernel)

theorem w127_263_277_751 : Excluded (⟨751,18204648178148097,36028797018963968,18204648178148097,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(263,1),(139,1),(127,1),(103,1),(61,1),(3,1)] [823,761,1523,1667,1051] [3,13,5,3,7,0,3,5,5,0,0,11,7,0,0,19,3,11,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime263 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_263_277_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,36361515127482157,72057594037927936,36361515127482157,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72770811483778351,144115188075855872,72770811483778351,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72774936481949347,144115188075855872,72774936481949347,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1051 2 263 (by decide) (by decide)]
    exact @w127_263_277_751_1051

theorem w127_263_277_487_751_823_1051 : Excluded (⟨1051,4640780145692723943,9223372036854775808,4640780145692723943,false⟩ : State) := by
  apply split _ [(1051,1),(823,1),(751,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [1523,1667] [23,5,37,3,0,11,11,3,0,3,5,11,3,23,19,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1051 | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18550940057454116969,36893488147419103232,18550940057454116969,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18551991613596572693,36893488147419103232,18551991613596572693,false⟩ : State) rfl (by decide +kernel)

end Core3139HighClosure.Astra47103
