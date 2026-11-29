import HighAstra47103W002
import HighAstra47103W004

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_131_277_487_523_751_823_6007_8191_16381 : Excluded (⟨16381,302585472067310942744163,604462909807314587353088,302585472067310942744163,false⟩ : State) := by
  apply split _ [(16381,1),(6007,1),(823,1),(523,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [17791] [3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_16381_17791

theorem w127_131_277_487_523_751_823_6007_8191 : Excluded (⟨8191,151301971900576517429793,302231454903657293676544,151301971900576517429793,false⟩ : State) := by
  apply split _ [(8191,1),(6007,1),(823,1),(523,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [17791,8863,15583,16381] [3,11,5,73,3,0,11,0,3,5,0,13,3,5,7,3,5,41,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_16381

theorem w127_131_277_487_523_751_823_6007_8863_15583 : Excluded (⟨15583,18911707924096486076133,37778931862957161709568,18911707924096486076133,false⟩ : State) := by
  apply split _ [(15583,1),(8863,1),(6007,1),(823,1),(523,1),(139,1),(127,1),(3,1)] [] [3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_6007_8863 : Excluded (⟨8863,591028797987228949437,1180591620717411303424,591028797987228949437,false⟩ : State) := by
  apply split _ [(8863,1),(6007,1),(823,1),(523,1),(487,1),(139,1),(127,1),(3,1)] [15583] [11,73,3,11,0,13,7,3,5,41] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8863_15583

theorem w127_131_277_487_523_751_823_6007 : Excluded (⟨6007,18471733842092115423,36893488147419103232,18471733842092115423,false⟩ : State) := by
  apply split _ [(6007,1),(823,1),(523,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [8191,6143,8863] [0,0,11,3,5,73,3,7,11,0,17,5,3,13,3,5,7,29,3,5,41] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,37823953663990621681163,75557863725914323419136,37823953663990621681163,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8863

theorem w127_131_277_487_523_751_823 : Excluded (⟨823,2309351109607321239,4611686018427387904,2309351109607321239,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [8191,6143,1523,4447,1667,8863,3323,5843,3137,6007,9011,4937] [3,23,3,0,5,37,0,11,5,3,17,3,0,11,5,73,11,3,0,3,7,0,5,7,3,5,3,0,11,0,17,7,3,5,3,23,0,13,5,3,47,3,0,5,7,19,3,0,3,5,0,5,3,29,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8191
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,4728781288772591457059,9444732965739290427392,4728781288772591457059,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9231343149427690937,18446744073709551616,9231343149427690937,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9231866426176029989,18446744073709551616,9231866426176029989,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,9234625435890647987,18446744073709551616,9234625435890647987,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @no_three (⟨5843,9235823773740984257,18446744073709551616,9235823773740984257,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,4617230357449437047,9223372036854775808,4617230357449437047,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,9236379426840466793,18446744073709551616,9236379426840466793,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,4617766880571626147,9223372036854775808,4617766880571626147,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_4447_6007_8191_8863_8893 : Excluded (⟨8893,38762916882230275167296469,77371252455336267181195264,38762916882230275167296469,false⟩ : State) := by
  apply split _ [(8893,1),(8863,1),(8191,1),(6007,1),(523,1),(487,1),(127,1),(103,1),(3,1)] [9887] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8863 | exact prime8191 | exact prime6007 | exact prime523 | exact prime487 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9887 5 309 (by decide) (by decide)]
    exact @no_three (⟨9887,1240287893898416603815728767,2475880078570760549798248448,1240287893898416603815728767,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_4447_6007_8191_8863 : Excluded (⟨8863,19383637847214442108283751,38685626227668133590597632,19383637847214442108283751,false⟩ : State) := by
  apply split _ [(8863,1),(8191,1),(6007,1),(4447,1),(523,1),(487,1),(127,1),(103,1),(3,1)] [9887,8893] [0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime8191 | exact prime6007 | exact prime4447 | exact prime523 | exact prime487 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9887 5 309 (by decide) (by decide)]
    exact @no_three (⟨9887,620213680891291874189648693,1237940039285380274899124224,620213680891291874189648693,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_4447_6007_8191_8863_8893

theorem w127_131_277_487_523_751_4447_6007_8191_8893 : Excluded (⟨8893,1211477826512217784197351,2417851639229258349412352,1211477826512217784197351,false⟩ : State) := by
  apply split _ [(8893,1),(8191,1),(6007,1),(523,1),(487,1),(277,1),(127,1),(103,1),(3,1)] [9887] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8191 | exact prime6007 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9887 5 309 (by decide) (by decide)]
    exact @no_three (⟨9887,38763369808175719198573493,77371252455336267181195264,38763369808175719198573493,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_4447_6007_8191 : Excluded (⟨8191,605807027381067411034029,1208925819614629174706176,605807027381067411034029,false⟩ : State) := by
  apply split _ [(8191,1),(6007,1),(4447,1),(523,1),(487,1),(277,1),(127,1),(103,1),(3,1)] [9887,8863,8893] [0,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8191 | exact prime6007 | exact prime4447 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9887 5 309 (by decide) (by decide)]
    exact @no_three (⟨9887,19383864335652470850787847,38685626227668133590597632,19383864335652470850787847,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_4447_6007_8191_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_4447_6007_8191_8893

theorem w127_131_277_487_523_751_4447_6007 : Excluded (⟨6007,73960081477361422419,147573952589676412928,73960081477361422419,false⟩ : State) := by
  apply split _ [(6007,1),(4447,1),(523,1),(487,1),(277,1),(127,1),(103,1),(3,1)] [8191,6143] [0,0,3,3,5,17,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime6007 | exact prime4447 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_4447_6007_8191
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,151445593505143739306639,302231454903657293676544,151445593505143739306639,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_4447 : Excluded (⟨4447,9246549224154890667,18446744073709551616,9246549224154890667,false⟩ : State) := by
  apply split _ [(4447,1),(751,1),(523,1),(487,1),(277,1),(127,1),(103,1),(3,1)] [6143,4943,5843,6007] [0,3,0,5,17,3,0,5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,18933850627994497789127,37778931862957161709568,18933850627994497789127,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4943 4 309 (by decide) (by decide)]
    exact @no_three (⟨4943,147914863478956713809,295147905179352825856,147914863478956713809,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @no_three (⟨5843,36979867978601660621,73786976294838206464,36979867978601660621,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_4447_6007

theorem w127_131_277_487_523_751_6007 : Excluded (⟨6007,2311772279143970703,4611686018427387904,2311772279143970703,false⟩ : State) := by
  apply split _ [(6007,1),(523,1),(487,1),(277,1),(139,1),(127,1),(103,1),(3,1)] [6143] [0,3,5,7,17,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime6007 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,4733739036927137342843,9444732965739290427392,4733739036927137342843,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751 : Excluded (⟨751,289019640692046279,576460752303423488,289019640692046279,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(487,1),(277,1),(139,1),(127,1),(103,1),(3,1)] [6143,823,4943,761,1523,4447,1667,3323,5843,3137,6007] [3,23,3,13,5,37,0,0,3,5,3,5,7,0,5,3,17,0,0,11,5,11,3,0,7,0,5,7,3,5,3,11,0,17,7,3,5,23,0,5,3,47,0,5,19,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,591815884257080097299,1180591620717411303424,591815884257080097299,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4943 4 309 (by decide) (by decide)]
    exact @no_three (⟨4943,4623378912429724133,9223372036854775808,4623378912429724133,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,577280699649992699,1152921504606846976,577280699649992699,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1155319981034085257,2305843009213693952,1155319981034085257,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1155385470104655029,2305843009213693952,1155385470104655029,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,1155730765366630307,2305843009213693952,1155730765366630307,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @no_three (⟨5843,1155880739605493777,2305843009213693952,1155880739605493777,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,577855075112140967,1152921504606846976,577855075112140967,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_6007

theorem w127_131_277_487_523_823_4447 : Excluded (⟨4447,4623812528790548859,9223372036854775808,4623812528790548859,false⟩ : State) := by
  apply split _ [(4447,1),(823,1),(523,1),(487,1),(277,1),(127,1),(47,1),(3,1)] [6143,5843,4937] [0,3,13,5,17,0,5,29,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,9468026788120113880279,18889465931478580854784,9468026788120113880279,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @no_three (⟨5843,18492085287969320317,36893488147419103232,18492085287969320317,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,9245752310505848407,18446744073709551616,9245752310505848407,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_823 : Excluded (⟨823,144526634023360983,288230376151711744,144526634023360983,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(487,1),(277,1),(139,1),(127,1),(47,1),(3,1)] [6143,1523,4447,1667,3323,5843,3137,4937] [3,23,3,5,37,0,3,31,3,7,5,13,5,3,17,0,11,5,11,3,0,7,0,5,7,3,5,3,11,0,17,7,3,5,23,0,5,3,47,0,5,5,3,29,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,295942370935168839523,590295810358705651712,295942370935168839523,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,577727201096007289,1152921504606846976,577727201096007289,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_823_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,577759949441109733,1152921504606846976,577759949441109733,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,577932617159601139,1152921504606846976,577932617159601139,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @no_three (⟨5843,578007613003763329,1152921504606846976,578007613003763329,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,288961154194571959,576460752303423488,288961154194571959,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,288994731540434659,576460752303423488,288994731540434659,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_4447 : Excluded (⟨4447,578678846252037099,1152921504606846976,578678846252037099,false⟩ : State) := by
  apply split _ [(4447,1),(523,1),(487,1),(277,1),(127,1),(103,1),(47,1),(3,1)] [4943] [13,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4943 4 309 (by decide) (by decide)]
    exact @no_three (⟨4943,9256988792957344273,18446744073709551616,9256988792957344273,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523 : Excluded (⟨523,18087780442777863,36028797018963968,18087780442777863,false⟩ : State) := by
  apply split _ [(523,1),(487,1),(277,1),(139,1),(127,1),(103,1),(47,1),(3,1)] [751,563,823,617,761,1523,4447,1667,3323,3137] [3,23,3,13,5,37,0,3,31,0,7,5,13,0,3,5,0,5,7,5,3,17,0,0,11,3,11,3,0,7,0,5,7,3,5,3,11,0,7,3,5,23,5,3,47,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_277_487_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,72222839640311609,144115188075855872,72222839640311609,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_487_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,36117024379268419,72057594037927936,36117024379268419,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,36128086396204603,72057594037927936,36128086396204603,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72303647281760329,144115188075855872,72303647281760329,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72307745798826613,144115188075855872,72307745798826613,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,72329355488990179,144115188075855872,72329355488990179,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,36164032663476199,72057594037927936,36164032663476199,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487 : Excluded (⟨487,4530591277254111,9007199254740992,4530591277254111,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(139,1),(131,1),(127,1),(103,1),(47,1),(3,1)] [751,563,823,617,761,1523,523,1571,1667,3323] [7,3,23,13,5,37,0,3,31,0,7,5,0,3,5,0,5,7,3,5,3,0,0,11,0,3,5,5,0,7,3,11,3,7,0,5,7,3,5,11,0,7,3,23] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,18090233255986273,36028797018963968,18090233255986273,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,9046520446814843,18014398509481984,9046520446814843,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,9049291238819891,18014398509481984,9049291238819891,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18110473793328113,36028797018963968,18110473793328113,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w127_131_277_487_523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,18110836886936917,36028797018963968,18110836886936917,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18111500381732861,36028797018963968,18111500381732861,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,18116913133953563,36028797018963968,18116913133953563,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_1951 : Excluded (⟨1951,18150274295529303,36028797018963968,18150274295529303,false⟩ : State) := by
  apply split _ [(1951,1),(277,1),(139,1),(131,1),(127,1),(103,1),(47,1),(3,1)] [] [23,5,7,3,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_823_1951 : Excluded (⟨1951,145025978108938023,288230376151711744,145025978108938023,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(277,1),(139,1),(131,1),(127,1),(47,1),(3,1)] [] [23,37,31,5,3,11,5,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_823 : Excluded (⟨823,4534384758916053,9007199254740992,4534384758916053,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(139,1),(131,1),(127,1),(61,1),(47,1),(3,1)] [1951,2927,1523,1571,1667] [3,23,5,3,7,5,3,0,7,0,5,3,0,3,5,0,11,3,7,0,3,5,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime139 | exact prime131 | exact prime127 | exact prime61 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2927 4 183 (by decide) (by decide)]
    exact @no_three (⟨2927,72525378083864957,144115188075855872,72525378083864957,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18125637763331099,36028797018963968,18125637763331099,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,18126001160959591,36028797018963968,18126001160959591,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18126665211302303,36028797018963968,18126665211302303,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_1951_4447 : Excluded (⟨4447,37043157158780681091,73786976294838206464,37043157158780681091,false⟩ : State) := by
  apply split _ [(4447,1),(1951,1),(751,1),(523,1),(277,1),(127,1),(103,1),(3,1)] [4943] [0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime1951 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4943 4 309 (by decide) (by decide)]
    exact @no_three (⟨4943,592570633772986752857,1180591620717411303424,592570633772986752857,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_1951 : Excluded (⟨1951,1157858971232407167,2305843009213693952,1157858971232407167,false⟩ : State) := by
  apply split _ [(1951,1),(751,1),(523,1),(277,1),(139,1),(127,1),(103,1),(3,1)] [4447,3323,3137] [23,3,37,5,7,3,17,11,3,0,5,5,3,0,3,47,0,3,5,47] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_523_751_1951_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,4630042552834282811,9223372036854775808,4630042552834282811,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,2314979982636112991,4611686018427387904,2314979982636112991,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_823_1951_4447_6007 : Excluded (⟨6007,2367490797751227990267,4722366482869645213696,2367490797751227990267,false⟩ : State) := by
  apply split _ [(6007,1),(4447,1),(1951,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [6143] [0,5,17,5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime6007 | exact prime4447 | exact prime1951 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,4847831990195264514736727,9671406556917033397649408,4847831990195264514736727,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_823_1951_4447 : Excluded (⟨4447,295985614967733014931,590295810358705651712,295985614967733014931,false⟩ : State) := by
  apply split _ [(4447,1),(1951,1),(823,1),(751,1),(523,1),(277,1),(127,1),(3,1)] [6143,6007,4937] [0,5,17,5,0,5,29,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime1951 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,606079877582261303573711,1208925819614629174706176,606079877582261303573711,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @w127_131_277_523_751_823_1951_4447_6007
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,591851349167961885263,1180591620717411303424,591851349167961885263,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_823_1951_6007 : Excluded (⟨6007,74000724283206811479,147573952589676412928,74000724283206811479,false⟩ : State) := by
  apply split _ [(6007,1),(1951,1),(823,1),(523,1),(277,1),(139,1),(127,1),(3,1)] [6143] [0,5,7,17,5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime6007 | exact prime1951 | exact prime823 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,151528816423913147638499,302231454903657293676544,151528816423913147638499,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_823_1951 : Excluded (⟨1951,9251630420623991247,18446744073709551616,9251630420623991247,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(751,1),(523,1),(277,1),(139,1),(127,1),(3,1)] [6143,4447,3323,3137,6007,4937] [23,3,37,0,3,17,11,5,3,0,5,5,3,0,3,47,0,5,3,0,5,3,0,47] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,18944255224631059410107,37778931862957161709568,18944255224631059410107,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_523_751_823_1951_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,36995388553229269451,73786976294838206464,36995388553229269451,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,18497364327276902831,36893488147419103232,18497364327276902831,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @w127_131_277_523_751_823_1951_6007
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,18499513724836227131,36893488147419103232,18499513724836227131,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_823_4447 : Excluded (⟨4447,9254291395710770841,18446744073709551616,9254291395710770841,false⟩ : State) := by
  apply split _ [(4447,1),(823,1),(751,1),(523,1),(277,1),(127,1),(61,1),(3,1)] [4937] [5,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,18504834597255599693,36893488147419103232,18504834597255599693,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_523_751_823 : Excluded (⟨823,289261637959027917,576460752303423488,289261637959027917,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(277,1),(139,1),(127,1),(61,1),(3,1)] [1951,2927,1523,4447,1667,3323,3137,4937] [3,23,3,5,37,3,0,3,7,0,5,3,17,0,11,11,3,0,7,0,5,3,5,3,11,0,5,3,47,0,19,3,5,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_277_523_751_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2927 4 183 (by decide) (by decide)]
    exact @no_three (⟨2927,4626605542656145973,9223372036854775808,4626605542656145973,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1156287334938581411,2305843009213693952,1156287334938581411,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @w127_131_277_523_751_823_4447
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1156352878843404167,2305843009213693952,1156352878843404167,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,1156698463222442561,2305843009213693952,1156698463222442561,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,578338915409477741,1152921504606846976,578338915409477741,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,578406118511025041,1152921504606846976,578406118511025041,false⟩ : State) rfl (by decide +kernel)

end Core3139HighClosure.Astra47103
