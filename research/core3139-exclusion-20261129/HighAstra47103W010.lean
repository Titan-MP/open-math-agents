import HighAstra47103W009

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_277_751 : Excluded (⟨751,2284233421592727,4503599627370496,2284233421592727,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(139,1),(127,1),(103,1),(61,1),(11,1),(3,2)] [1151,1097,823,761,1523] [3,13,5,0,3,5,7,3,7,0,3,0,5,5,0,0,11,7,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,292128074250358753,576460752303423488,292128074250358753,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,4564306126570531,9007199254740992,4564306126570531,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_277_751_761
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_751_1523

theorem w127_277_281_487_823_1123 : Excluded (⟨1123,72630792485683179,144115188075855872,72630792485683179,false⟩ : State) := by
  apply split _ [(1123,1),(823,1),(487,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [2111,1523,1667] [23,5,3,0,3,0,3,0,5,11,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,4646169785978096693,9223372036854775808,4646169785978096693,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,290332537941457957,576460752303423488,290332537941457957,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,290348995380416929,576460752303423488,290348995380416929,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_281_487_823 : Excluded (⟨823,18173867042276913,36028797018963968,18173867042276913,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(281,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [2111,1523,1667,1123] [3,23,5,3,5,0,5,3,0,11,3,7,0,3,5,11,0,3,5,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime281 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,1162576767462017071,2305843009213693952,1162576767462017071,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72647767730676479,144115188075855872,72647767730676479,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72651885754138163,144115188075855872,72651885754138163,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_277_281_487_823_1123

theorem w127_277_281_487_1123 : Excluded (⟨1123,9089880469046619,18014398509481984,9089880469046619,false⟩ : State) := by
  apply split _ [(1123,1),(487,1),(277,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [2111,1523,1667] [23,5,3,0,3,5,3,0,0,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,581476899095679173,1152921504606846976,581476899095679173,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36335663922199477,72057594037927936,36335663922199477,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36337723601680369,72057594037927936,36337723601680369,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_281_487 : Excluded (⟨487,2274493688158593,4503599627370496,2274493688158593,false⟩ : State) := by
  apply split _ [(487,1),(281,1),(277,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [823,617,761,1523,1667,1123] [7,3,13,5,19,3,17,5,0,3,0,5,3,5,0,0,3,11,7,0,7,3,11,3,0,5,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime281 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_281_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,4541626555319909,9007199254740992,4541626555319909,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,4543017576610733,9007199254740992,4543017576610733,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9092004952927919,18014398509481984,9092004952927919,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9092520331319843,18014398509481984,9092520331319843,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_277_281_487_1123

theorem w127_277_281_823_1123_1951 : Excluded (⟨1951,290970587555580867,576460752303423488,290970587555580867,false⟩ : State) := by
  apply split _ [(1951,1),(1123,1),(823,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [2111] [23,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1123 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,18613300313025188189,36893488147419103232,18613300313025188189,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_281_823_1123 : Excluded (⟨1123,9097491461245737,18014398509481984,9097491461245737,false⟩ : State) := by
  apply split _ [(1123,1),(823,1),(277,1),(139,1),(127,1),(61,1),(11,1),(3,1)] [1951,1523,1667] [5,3,0,7,3,0,0,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_277_281_823_1123_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36366087914638471,72057594037927936,36366087914638471,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36368149318696987,72057594037927936,36368149318696987,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_281_823 : Excluded (⟨823,2276398130552139,4503599627370496,2276398130552139,false⟩ : State) := by
  apply split _ [(823,1),(281,1),(277,1),(139,1),(127,1),(61,1),(11,1),(3,1)] [1523,1667,1123] [3,5,3,5,3,7,3,5,0,11,7,0,3,11,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime281 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9099617723965637,18014398509481984,9099617723965637,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9100133533885889,18014398509481984,9100133533885889,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_277_281_823_1123

theorem w127_277_281_1123 : Excluded (⟨1123,1138568190168057,2251799813685248,1138568190168057,false⟩ : State) := by
  apply split _ [(1123,1),(277,1),(139,1),(127,1),(103,1),(61,1),(11,1),(3,1)] [1523,1667] [5,3,7,3,3,5,0,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1123 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4551284392719031,9007199254740992,4551284392719031,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4551542381319307,9007199254740992,4551542381319307,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_281 : Excluded (⟨281,284895513301179,562949953421312,284895513301179,false⟩ : State) := by
  apply split _ [(281,1),(277,1),(139,1),(127,1),(103,1),(61,1),(11,1),(3,1)] [383,487,823,617,761,1523,1123] [7,3,0,13,5,3,19,3,17,5,0,3,5,17,7,3,3,0,3,0,5,3,5,0,0,3,11,7,7,3,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime281 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,36371660531450519,72057594037927936,36371660531450519,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_277_281_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_281_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,568869034649927,1125899906842624,568869034649927,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,569043269349599,1125899906842624,569043269349599,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1138834295951957,2251799813685248,1138834295951957,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1123 2 281 (by decide) (by decide)]
    exact @w127_277_281_1123

theorem w127_277_563_823 : Excluded (⟨823,4560897322067097,9007199254740992,4560897322067097,false⟩ : State) := by
  apply split _ [(823,1),(563,1),(277,1),(139,1),(127,1),(61,1),(11,1),(3,1)] [1523] [3,5,3,5,3,7,3,5,0,11,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime563 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18231618429155351,36028797018963968,18231618429155351,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_563 : Excluded (⟨563,570804889639017,1125899906842624,570804889639017,false⟩ : State) := by
  apply split _ [(563,1),(277,1),(139,1),(127,1),(103,1),(61,1),(11,1),(3,1)] [823,617,761] [3,13,19,3,5,3,17,3,0,0,5,5,0,11,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_563_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,1139762514263021,2251799813685248,1139762514263021,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,1140111603714677,2251799813685248,1140111603714677,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_1033 : Excluded (⟨1033,285632868236931,562949953421312,285632868236931,false⟩ : State) := by
  apply split _ [(1033,1),(277,1),(139,1),(127,1),(103,1),(61,1),(3,2)] [1151,1097] [0,0,5,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,36529270148967509,72057594037927936,36529270148967509,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,570745458025343,1125899906842624,570745458025343,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_751_823_1523 : Excluded (⟨1523,582474806751651627,1152921504606846976,582474806751651627,false⟩ : State) := by
  apply split _ [(1523,1),(823,1),(751,1),(487,1),(277,1),(139,1),(11,1),(3,1)] [1667] [5,0,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2328502404928065377,4611686018427387904,2328502404928065377,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_751_823_1667 : Excluded (⟨1667,582507824213783919,1152921504606846976,582507824213783919,false⟩ : State) := by
  apply split _ [(1667,1),(823,1),(751,1),(487,1),(277,1),(127,1),(11,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1667 | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_487_751_823 : Excluded (⟨823,145714314755337669,288230376151711744,145714314755337669,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(139,1),(127,1),(11,1),(3,2)] [1151,1583,1523,1667] [3,5,0,3,5,0,5,0,11,7,0,3,11,7,3,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,18635241809265961891,36893488147419103232,18635241809265961891,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1583 4 99 (by decide) (by decide)]
    exact @no_three (⟨1583,2329957174320197273,4611686018427387904,2329957174320197273,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_487_751_823_1523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @w127_277_487_751_823_1667

theorem w127_277_487_751_761_823 : Excluded (⟨823,291046177240976289,576460752303423488,291046177240976289,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(751,1),(487,1),(277,1),(139,1),(11,1),(3,1)] [1667] [3,23,5,3,5,11,7,0,3,11,7,3,19,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1163486756500497539,2305843009213693952,1163486756500497539,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_751_761 : Excluded (⟨761,36424977224569329,72057594037927936,36424977224569329,false⟩ : State) := by
  apply split _ [(761,1),(751,1),(487,1),(277,1),(139,1),(103,1),(11,1),(3,1)] [823,1667] [3,13,5,3,5,0,3,5,11,7,0,3,11,7,19,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_487_751_761_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145612558832990579,288230376151711744,145612558832990579,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_751_1523 : Excluded (⟨1523,72897819070984347,144115188075855872,72897819070984347,false⟩ : State) := by
  apply split _ [(1523,1),(751,1),(487,1),(277,1),(139,1),(103,1),(11,1),(3,1)] [1667] [5,3,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,291416461370098097,576460752303423488,291416461370098097,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_751_1667 : Excluded (⟨1667,72901951268553759,144115188075855872,72901951268553759,false⟩ : State) := by
  apply split _ [(1667,1),(751,1),(487,1),(277,1),(127,1),(103,1),(11,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1667 | exact prime751 | exact prime487 | exact prime277 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_487_751 : Excluded (⟨751,18236420923207509,36028797018963968,18236420923207509,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(139,1),(127,1),(103,1),(11,1),(3,2)] [1151,1583,823,761,1523,1667] [3,13,5,0,3,5,7,0,0,3,5,5,0,0,11,7,0,3,11,7,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,2332235609179093651,4611686018427387904,2332235609179093651,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1583 4 99 (by decide) (by decide)]
    exact @no_three (⟨1583,291598528499368553,576460752303423488,291598528499368553,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @w127_277_487_751_761
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_487_751_1523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @w127_277_487_751_1667

theorem w127_277_487_563_823 : Excluded (⟨823,36412409767978299,72057594037927936,36412409767978299,false⟩ : State) := by
  apply split _ [(823,1),(563,1),(487,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [1523,1667] [3,5,3,5,5,0,11,7,0,3,11,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime563 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145554068442600917,288230376151711744,145554068442600917,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145562319144412049,288230376151711744,145562319144412049,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_563 : Excluded (⟨563,4557081659904939,9007199254740992,4557081659904939,false⟩ : State) := by
  apply split _ [(563,1),(487,1),(277,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [823,617,761,1523,1667] [3,13,5,19,3,5,0,3,0,5,5,0,0,11,7,0,3,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime563 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_487_563_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,9099415482722807,18014398509481984,9099415482722807,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,9102202475558159,18014398509481984,9102202475558159,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18216365795368037,36028797018963968,18216365795368037,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18217398386238689,36028797018963968,18217398386238689,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_1033_1523 : Excluded (⟨1523,9115536508936791,18014398509481984,9115536508936791,false⟩ : State) := by
  apply split _ [(1523,1),(1033,1),(487,1),(277,1),(139,1),(103,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime1033 | exact prime487 | exact prime277 | exact prime139 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_487_1033 : Excluded (⟨1033,2280380439858777,4503599627370496,2280380439858777,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(277,1),(139,1),(127,1),(103,1),(3,2)] [1151,1523] [5,0,5,0,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,291635320697494703,576460752303423488,291635320697494703,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_487_1033_1523

theorem w127_277_487_823_1033_1523 : Excluded (⟨1523,72835791717038631,144115188075855872,72835791717038631,false⟩ : State) := by
  apply split _ [(1523,1),(1033,1),(823,1),(487,1),(277,1),(139,1),(3,1)] [1667] [5,0,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime1033 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,291168500700967381,576460752303423488,291168500700967381,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_823_1033_1667 : Excluded (⟨1667,72839920398600507,144115188075855872,72839920398600507,false⟩ : State) := by
  apply split _ [(1667,1),(1033,1),(823,1),(487,1),(277,1),(127,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1667 | exact prime1033 | exact prime823 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_487_823_1033 : Excluded (⟨1033,18220903902949257,36028797018963968,18220903902949257,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(277,1),(139,1),(127,1),(3,2)] [1151,1523,1667] [5,0,0,11,0,3,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,2330251154699399423,4611686018427387904,2330251154699399423,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_487_823_1033_1523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @w127_277_487_823_1033_1667

theorem w127_277_487_823_1523 : Excluded (⟨1523,36453150355962219,72057594037927936,36453150355962219,false⟩ : State) := by
  apply split _ [(1523,1),(823,1),(487,1),(277,1),(139,1),(47,1),(11,1),(3,1)] [1667] [5,0,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145725183797095969,288230376151711744,145725183797095969,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_487_823_1667 : Excluded (⟨1667,36455216695136943,72057594037927936,36455216695136943,false⟩ : State) := by
  apply split _ [(1667,1),(823,1),(487,1),(277,1),(127,1),(47,1),(11,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1667 | exact prime823 | exact prime487 | exact prime277 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

end Core3139HighClosure.Astra47103
