import HighAstra47103WPrimes

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_131_823 : Excluded (⟨823,2275377189492171,4503599627370496,2275377189492171,false⟩ : State) := by
  apply split _ [(823,1),(139,2),(131,1),(127,1),(61,1),(47,1),(3,1)] [1523,1571,1667] [3,5,3,7,3,7,5,0,3,0,11,7,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime139 | exact prime131 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9095536639361093,18014398509481984,9095536639361093,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,9095718994127737,18014398509481984,9095718994127737,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9096052217945921,18014398509481984,9096052217945921,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_523_751_1951 : Excluded (⟨1951,581019483759222369,1152921504606846976,581019483759222369,false⟩ : State) := by
  apply split _ [(1951,1),(751,1),(523,1),(139,2),(127,1),(103,1),(3,1)] [] [23,7,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime751 | exact prime523 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_523_751_823_1951 : Excluded (⟨1951,4642514904212038929,9223372036854775808,4642514904212038929,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(751,1),(523,1),(139,2),(127,1),(3,1)] [] [23,3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime751 | exact prime523 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_523_751_823 : Excluded (⟨823,145152951900017619,288230376151711744,145152951900017619,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(139,2),(127,1),(61,1),(3,1)] [1951,1523,1667] [3,23,5,3,0,7,5,3,0,11,3,7,0,5,3,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_523_751_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,580230828723692477,1152921504606846976,580230828723692477,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,580263718986401369,1152921504606846976,580263718986401369,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_523_751 : Excluded (⟨751,18166165304619459,36028797018963968,18166165304619459,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(139,2),(127,1),(103,1),(61,1),(3,1)] [1951,823,761,1523,1667] [3,23,13,5,3,0,7,0,3,5,5,3,0,0,11,3,7,0,5,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_523_751_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_523_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,36284650385342279,72057594037927936,36284650385342279,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72616980994581197,144115188075855872,72616980994581197,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72621097272903209,144115188075855872,72621097272903209,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_523_1951 : Excluded (⟨1951,36362071553506593,72057594037927936,36362071553506593,false⟩ : State) := by
  apply split _ [(1951,1),(523,1),(139,2),(127,1),(103,1),(47,1),(3,1)] [] [23,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime523 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_523_823_1951 : Excluded (⟨1951,290543542607144913,576460752303423488,290543542607144913,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(523,1),(139,2),(127,1),(47,1),(3,1)] [] [23,5,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime523 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_523_823 : Excluded (⟨823,9084139466445843,18014398509481984,9084139466445843,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(139,2),(127,1),(61,1),(47,1),(3,1)] [1951,1523,1667] [3,23,5,3,7,5,3,0,7,5,3,0,11,3,7,0,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_523_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36312714980044669,72057594037927936,36312714980044669,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36314773358669593,72057594037927936,36314773358669593,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_523 : Excluded (⟨523,1136897162872323,2251799813685248,1136897162872323,false⟩ : State) := by
  apply split _ [(523,1),(139,2),(127,1),(103,1),(61,1),(47,1),(3,1)] [751,563,1951,823,617,761,1523,1667] [3,23,13,5,0,3,0,7,3,0,17,7,0,3,0,5,5,3,0,0,3,11,7,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,4539525551043389,9007199254740992,4539525551043389,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_523_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,2270115046900399,4503599627370496,2270115046900399,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,2270810343689863,4503599627370496,2270810343689863,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4544604669434509,9007199254740992,4544604669434509,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4544862279396073,9007199254740992,4544862279396073,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_751_1951 : Excluded (⟨1951,290018212679627799,576460752303423488,290018212679627799,false⟩ : State) := by
  apply split _ [(1951,1),(751,1),(277,1),(139,1),(131,1),(127,1),(103,1),(3,1)] [] [23,37,7,3,11,5,7,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime751 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_751_823_1951 : Excluded (⟨1951,2317329990634307559,4611686018427387904,2317329990634307559,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(751,1),(277,1),(139,1),(131,1),(127,1),(3,1)] [3323] [23,37,3,11,5,7,3,5,5,0,3,3,47] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,9266531358457044547,18446744073709551616,9266531358457044547,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_751_823 : Excluded (⟨823,72453679871190549,144115188075855872,72453679871190549,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(139,1),(131,1),(127,1),(61,1),(3,1)] [1951,2927,1523,1571,1667,3323] [3,23,5,37,3,0,7,0,5,3,0,11,3,5,0,7,11,3,7,0,5,3,5,11,0,19,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_751_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2927 4 183 (by decide) (by decide)]
    exact @no_three (⟨2927,1158862956191118781,2305843009213693952,1158862956191118781,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,289624552345992667,576460752303423488,289624552345992667,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,289630358976184103,576460752303423488,289630358976184103,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,289640969652936799,576460752303423488,289640969652936799,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,289727530940994217,576460752303423488,289727530940994217,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_751 : Excluded (⟨751,9067714491777189,18014398509481984,9067714491777189,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(139,1),(131,1),(127,1),(103,1),(61,1),(3,1)] [1951,2927,823,761,1523,1571,1667] [3,23,13,5,3,0,7,0,0,3,5,7,5,3,0,0,3,5,5,0,11,3,7,0,3,5,11,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_751_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2927 4 183 (by decide) (by decide)]
    exact @no_three (⟨2927,145033881516020941,288230376151711744,145033881516020941,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,18111629207985409,36028797018963968,18111629207985409,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36247058191539787,72057594037927936,36247058191539787,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,36247784902244183,72057594037927936,36247784902244183,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36249112848423439,72057594037927936,36249112848423439,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_751_823_4447_6007 : Excluded (⟨6007,148023135092887691163,295147905179352825856,148023135092887691163,false⟩ : State) := by
  apply split _ [(6007,1),(4447,1),(823,1),(487,1),(277,1),(131,1),(127,1),(3,1)] [6143,6287] [0,5,0,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime6007 | exact prime4447 | exact prime823 | exact prime487 | exact prime277 | exact prime131 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,303102039625203028938103,604462909807314587353088,303102039625203028938103,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6287 4 393 (by decide) (by decide)]
    exact @no_three (⟨6287,2367993512287493420717,4722366482869645213696,2367993512287493420717,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_751_823_4447 : Excluded (⟨4447,18505972108333387059,36893488147419103232,18505972108333387059,false⟩ : State) := by
  apply split _ [(4447,1),(823,1),(751,1),(487,1),(277,1),(131,1),(127,1),(3,1)] [6143,5843,6007,4937] [0,5,0,0,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime131 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,37894062220497332234479,75557863725914323419136,37894062220497332234479,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @no_three (⟨5843,74011221785757686917,147573952589676412928,74011221785757686917,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @w127_131_277_487_751_823_4447_6007
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,37004448885719697007,73786976294838206464,37004448885719697007,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_751_823 : Excluded (⟨823,578441673725734383,1152921504606846976,578441673725734383,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(139,1),(131,1),(127,1),(3,1)] [1523,1571,4447,1667,3323,4937] [3,23,3,5,37,5,3,17,0,11,3,5,3,0,7,11,3,0,7,0,5,3,5,3,11,0,7,3,5,23,19,3,5,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2312248475286859489,4611686018427387904,2312248475286859489,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,2312294833137732101,4611686018427387904,2312294833137732101,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_487_751_823_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2312379544606233133,4611686018427387904,2312379544606233133,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,2313070615873183339,4611686018427387904,2313070615873183339,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,1156649065688112859,2305843009213693952,1156649065688112859,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_751 : Excluded (⟨751,72393064876975263,144115188075855872,72393064876975263,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(139,1),(131,1),(127,1),(103,1),(3,1)] [823,761,1523,1571,1667,3323] [3,23,3,13,5,37,0,3,5,5,7,5,3,17,0,0,11,3,5,3,5,0,7,11,3,7,0,5,3,5,11,0,7,3,5,23,19,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,144596121709654003,288230376151711744,144596121709654003,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,289382251463604529,576460752303423488,289382251463604529,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,289388053235949461,576460752303423488,289388053235949461,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,289398655035774013,576460752303423488,289398655035774013,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,289485143906364379,576460752303423488,289485143906364379,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_823 : Excluded (⟨823,36200743894952751,72057594037927936,36200743894952751,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(139,1),(131,1),(127,1),(47,1),(3,1)] [1523,1571,1667,3323] [3,23,3,5,37,3,31,7,5,5,3,17,0,11,3,5,3,0,7,11,3,7,0,5,3,5,11,0,7,3,5,23,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,144707960503971233,288230376151711744,144707960503971233,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,144710861727660997,288230376151711744,144710861727660997,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,144716163244331501,288230376151711744,144716163244331501,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,144759412711104683,288230376151711744,144759412711104683,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_8191_8863_15583_17791 : Excluded (⟨17791,2478766067498248461556473351,4951760157141521099596496896,2478766067498248461556473351,false⟩ : State) := by
  apply split _ [(17791,1),(15583,1),(8863,1),(8191,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [] [67] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime15583 | exact prime8863 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_8191_8863_15583_16381_17791 : Excluded (⟨17791,4957229514307020882524305941,9903520314283042199192993792,4957229514307020882524305941,false⟩ : State) := by
  apply split _ [(17791,1),(16381,1),(15583,1),(8863,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [19751] [67,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime16381 | exact prime15583 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,39655828326074511725693627639,79228162514264337593543950336,39655828326074511725693627639,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_8191_8863_15583_16381 : Excluded (⟨16381,38730532431492097277886489,77371252455336267181195264,38730532431492097277886489,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8863,1),(823,1),(751,1),(523,1),(139,1),(127,1),(3,1)] [17791] [3,0,5,67,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_8863_15583_16381_17791

theorem w127_131_277_487_523_751_823_8191_8863_15583 : Excluded (⟨15583,19366448394258700250483379,38685626227668133590597632,19366448394258700250483379,false⟩ : State) := by
  apply split _ [(15583,1),(8863,1),(8191,1),(823,1),(751,1),(523,1),(139,1),(127,1),(3,1)] [17791,16381] [3,5,0,5,67,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8863 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_8863_15583_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_8863_15583_16381

theorem w127_131_277_487_523_751_823_8191_8863_16381_17791 : Excluded (⟨17791,154923363503017337469635949,309485009821345068724781056,154923363503017337469635949,false⟩ : State) := by
  apply split _ [(17791,1),(16381,1),(8863,1),(823,1),(751,1),(523,1),(487,1),(127,1),(3,1)] [] [67] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime16381 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_8191_8863_16381 : Excluded (⟨16381,1210406808325524698346321,2417851639229258349412352,1210406808325524698346321,false⟩ : State) := by
  apply split _ [(16381,1),(8863,1),(823,1),(751,1),(523,1),(487,1),(139,1),(127,1),(3,1)] [17791] [3,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_8863_16381_17791

theorem w127_131_277_487_523_751_823_8191_8863 : Excluded (⟨8863,605240349612012258357531,1208925819614629174706176,605240349612012258357531,false⟩ : State) := by
  apply split _ [(8863,1),(8191,1),(823,1),(751,1),(523,1),(487,1),(139,1),(127,1),(3,1)] [15583,9011,16381] [3,11,5,73,3,11,0,13,5,7,3,0,3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_8863_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,2420692760920480452756197,4835703278458516698824704,2420692760920480452756197,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_8863_16381

theorem w127_131_277_487_523_751_823_8191_15583_16381 : Excluded (⟨16381,1210465698242503773662931,2417851639229258349412352,1210465698242503773662931,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(823,1),(751,1),(523,1),(277,1),(139,1),(127,1),(3,1)] [] [3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_8191_15583 : Excluded (⟨15583,605269796368008571520241,1208925819614629174706176,605269796368008571520241,false⟩ : State) := by
  apply split _ [(15583,1),(8191,1),(823,1),(751,1),(523,1),(277,1),(139,1),(127,1),(3,1)] [16381] [3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_15583_16381

theorem w127_131_277_487_523_751_823_8191 : Excluded (⟨8191,18915894938793568268649,37778931862957161709568,18915894938793568268649,false⟩ : State) := by
  apply split _ [(8191,1),(823,1),(751,1),(523,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [8863,15583,9011] [11,73,3,11,0,5,0,13,3,7,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,75655183885250263501463,151115727451828646838272,75655183885250263501463,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_8863_15583_16381 : Excluded (⟨16381,1239098400883779543847202997,2475880078570760549798248448,1239098400883779543847202997,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8863,1),(4447,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [19751] [3,5,67,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8863 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,9912285344615443406450427863,19807040628566084398385987584,9912285344615443406450427863,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_8863_15583 : Excluded (⟨15583,619587021649413237510068967,1237940039285380274899124224,619587021649413237510068967,false⟩ : State) := by
  apply split _ [(15583,1),(8863,1),(8191,1),(4447,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [19751,16381] [3,5,5,67,0,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8863 | exact prime8191 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,4956445226649477867177550493,9903520314283042199192993792,4956445226649477867177550493,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863_15583_16381

end Core3139HighClosure.Astra47103
