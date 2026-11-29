import HighAstra47103W008

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_277_383_751_1531 : Excluded (⟨1531,1165720456152821679,2305843009213693952,1165720456152821679,false⟩ : State) := by
  apply split _ [(1531,1),(751,1),(277,1),(139,1),(127,1),(103,1),(61,1),(11,1),(3,1)] [1951,1667] [5,0,3,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_277_383_751_1531_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4660086331910680429,9223372036854775808,4660086331910680429,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_751 : Excluded (⟨751,291620466823338147,576460752303423488,291620466823338147,false⟩ : State) := by
  apply split _ [(751,1),(383,1),(277,1),(139,1),(127,1),(103,1),(61,1),(11,1),(3,1)] [823,761,1523,1667,1531] [3,13,5,3,5,3,7,3,0,3,5,5,0,0,11,7,0,3,11,3,0,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_383_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,582475525597271207,1152921504606846976,582475525597271207,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1165716459243947501,2305843009213693952,1165716459243947501,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1165782537636701897,2305843009213693952,1165782537636701897,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_751_1531

theorem w127_277_383_1033_1531 : Excluded (⟨1531,145767973756913787,288230376151711744,145767973756913787,false⟩ : State) := by
  apply split _ [(1531,1),(1033,1),(277,1),(139,1),(127,1),(103,1),(61,1),(3,1)] [1667] [5,3,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime1033 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,582722331541427537,1152921504606846976,582722331541427537,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_1033 : Excluded (⟨1033,36465796178248191,72057594037927936,36465796178248191,false⟩ : State) := by
  apply split _ [(1033,1),(383,1),(277,1),(139,1),(127,1),(103,1),(61,1),(3,1)] [1523,1667,1531] [5,7,3,5,0,11,0,3,11,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145767473961868753,288230376151711744,145767473961868753,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145775736760526941,288230376151711744,145775736760526941,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_1033_1531

theorem w127_277_383_487_751_823_1531 : Excluded (⟨1531,74362871963473990413,147573952589676412928,74362871963473990413,false⟩ : State) := by
  apply split _ [(1531,1),(823,1),(751,1),(487,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [2111,1667] [23,5,5,0,3,3,3,0,5,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,4756970385299805871571,9444732965739290427392,4756970385299805871571,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,297273159623767726663,590295810358705651712,297273159623767726663,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_487_751_823 : Excluded (⟨823,18602860850431442409,36893488147419103232,18602860850431442409,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(383,1),(277,1),(139,1),(127,1),(11,1),(3,1)] [2111,1523,1667,1531,2297] [3,23,5,3,5,0,5,3,0,11,3,7,0,3,5,11,0,0,7,3,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,1190019371371538634103,2361183241434822606848,1190019371371538634103,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,74362616995294191047,147573952589676412928,74362616995294191047,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,74366832224626413659,147573952589676412928,74366832224626413659,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_487_751_823_1531
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2297 1 1149 (by decide) (by decide)]
    exact @no_three (⟨2297,37189531221445625077,73786976294838206464,37189531221445625077,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_487_751_1531 : Excluded (⟨1531,9306653477810232093,18446744073709551616,9306653477810232093,false⟩ : State) := by
  apply split _ [(1531,1),(751,1),(487,1),(277,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [2111,1667] [23,5,0,3,3,3,3,0,5,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime751 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,595343802777496968131,1180591620717411303424,595343802777496968131,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,37204295797385268343,73786976294838206464,37204295797385268343,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_487_751 : Excluded (⟨751,2328183071196158649,4611686018427387904,2328183071196158649,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(383,1),(277,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [2111,823,761,1523,1667,1531] [3,23,13,5,3,5,0,0,3,5,3,5,3,0,0,11,3,7,0,3,5,11,3,0,7,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,148933165554396694183,295147905179352825856,148933165554396694183,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_383_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,4650255425670017669,9223372036854775808,4650255425670017669,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9306621568062334967,18446744073709551616,9306621568062334967,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9307149111952029899,18446744073709551616,9307149111952029899,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_487_751_1531

theorem w127_277_383_487_1033_1531 : Excluded (⟨1531,1163754151141262529,2305843009213693952,1163754151141262529,false⟩ : State) := by
  apply split _ [(1531,1),(1033,1),(487,1),(277,1),(139,1),(127,1),(103,1),(3,1)] [1667] [23,5,3,3,0,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime1033 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4652225827224183779,9223372036854775808,4652225827224183779,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_487_1033 : Excluded (⟨1033,291128569488637197,576460752303423488,291128569488637197,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(383,1),(277,1),(139,1),(127,1),(103,1),(3,1)] [1523,1667,1531] [5,3,5,0,11,0,3,11,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1163750160974263651,2305843009213693952,1163750160974263651,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1163816127907813447,2305843009213693952,1163816127907813447,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_487_1033_1531

theorem w127_277_383_487_823_1033_1531 : Excluded (⟨1531,9298734625138437489,18446744073709551616,9298734625138437489,false⟩ : State) := by
  apply split _ [(1531,1),(1033,1),(823,1),(487,1),(277,1),(139,1),(127,1),(3,1)] [1667] [23,5,3,3,0,5,11,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime1033 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,37172639376752458739,73786976294838206464,37172639376752458739,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_487_823_1033 : Excluded (⟨1033,2326202064943188477,4611686018427387904,2326202064943188477,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(383,1),(277,1),(139,1),(127,1),(3,1)] [1523,1667,1531] [23,5,3,0,11,3,0,3,5,11,0,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9298702742541931891,18446744073709551616,9298702742541931891,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9299229837554664727,18446744073709551616,9299229837554664727,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_487_823_1033_1531

theorem w127_277_383_487_823_1531 : Excluded (⟨1531,4653868152174803661,9223372036854775808,4653868152174803661,false⟩ : State) := by
  apply split _ [(1531,1),(823,1),(487,1),(277,1),(139,1),(127,1),(47,1),(11,1),(3,1)] [2111,1667] [23,5,0,5,3,3,3,0,5,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime823 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,297706535431545773587,590295810358705651712,297706535431545773587,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18604312253418219911,36893488147419103232,18604312253418219911,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_487_823 : Excluded (⟨823,1164226977323938473,2305843009213693952,1164226977323938473,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(383,1),(277,1),(139,1),(127,1),(47,1),(11,1),(3,1)] [2111,1033,1523,1667,1531] [3,23,5,3,5,0,3,7,5,0,3,5,3,0,11,3,7,0,3,5,11,0,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,74475246943358609591,147573952589676412928,74475246943358609591,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_383_487_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4653852195444509959,9223372036854775808,4653852195444509959,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4654115998079149723,9223372036854775808,4654115998079149723,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_487_823_1531

theorem w127_277_383_487_1531 : Excluded (⟨1531,582440364123942621,1152921504606846976,582440364123942621,false⟩ : State) := by
  apply split _ [(1531,1),(487,1),(277,1),(139,1),(127,1),(103,1),(47,1),(11,1),(3,1)] [2111,1667] [23,5,0,3,3,3,0,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime487 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,37258533595928571907,73786976294838206464,37258533595928571907,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2328364717013458871,4611686018427387904,2328364717013458871,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_487 : Excluded (⟨487,145705198863141753,288230376151711744,145705198863141753,false⟩ : State) := by
  apply split _ [(487,1),(383,1),(277,1),(139,1),(127,1),(103,1),(47,1),(11,1),(3,1)] [751,563,1033,823,617,761,1523,1667,1531] [7,3,13,5,19,3,17,5,0,3,0,7,0,0,3,0,5,3,5,0,0,3,11,7,0,7,3,11,3,0,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_277_383_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,581787425247863879,1152921504606846976,581787425247863879,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_383_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_383_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,290938859865884989,576460752303423488,290938859865884989,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,291027969382810693,576460752303423488,291027969382810693,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,582438367109094199,1152921504606846976,582438367109094199,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,582471382505653003,1152921504606846976,582471382505653003,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_487_1531

theorem w127_277_383_823_1033_1531_1951 : Excluded (⟨1951,37252220233357477497,73786976294838206464,37252220233357477497,false⟩ : State) := by
  apply split _ [(1951,1),(1531,1),(1033,1),(823,1),(277,1),(139,1),(127,1),(3,1)] [] [23,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1531 | exact prime1033 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_383_823_1033_1531 : Excluded (⟨1531,1164728567009126667,2305843009213693952,1164728567009126667,false⟩ : State) := by
  apply split _ [(1531,1),(1033,1),(823,1),(277,1),(139,1),(127,1),(61,1),(3,1)] [1951,1667] [5,0,0,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime1033 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_277_383_823_1033_1531_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4656121153966940417,9223372036854775808,4656121153966940417,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_823_1033 : Excluded (⟨1033,291372332569886031,576460752303423488,291372332569886031,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(383,1),(277,1),(139,1),(127,1),(61,1),(3,1)] [1523,1667,1531] [5,7,0,11,0,3,11,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1164724573501145473,2305843009213693952,1164724573501145473,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1164790595669064781,2305843009213693952,1164790595669064781,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_823_1033_1531

theorem w127_277_383_823_1531_1951 : Excluded (⟨1951,18644141201012406453,36893488147419103232,18644141201012406453,false⟩ : State) := by
  apply split _ [(1951,1),(1531,1),(823,1),(277,1),(139,1),(127,1),(47,1),(11,1),(3,1)] [] [23,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1531 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_383_823_1531 : Excluded (⟨1531,582928043701566783,1152921504606846976,582928043701566783,false⟩ : State) := by
  apply split _ [(1531,1),(823,1),(277,1),(139,1),(127,1),(61,1),(47,1),(11,1),(3,1)] [1951,1667] [5,0,0,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime823 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_277_383_823_1531_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2330314265828565533,4611686018427387904,2330314265828565533,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383_823 : Excluded (⟨823,145827198391704819,288230376151711744,145827198391704819,false⟩ : State) := by
  apply split _ [(823,1),(383,1),(277,1),(139,1),(127,1),(61,1),(47,1),(11,1),(3,1)] [1033,1523,1667,1531] [3,5,3,5,3,7,0,3,7,3,5,0,11,7,0,3,11,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_383_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,582926045014610077,1152921504606846976,582926045014610077,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,582959088055088569,1152921504606846976,582959088055088569,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_823_1531

theorem w127_277_383_1531 : Excluded (⟨1531,72954542528871663,144115188075855872,72954542528871663,false⟩ : State) := by
  apply split _ [(1531,1),(277,1),(139,1),(127,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [1667] [5,3,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,291643219174170413,576460752303423488,291643219174170413,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_383 : Excluded (⟨383,18250548522898659,36028797018963968,18250548522898659,false⟩ : State) := by
  apply split _ [(383,1),(277,1),(139,1),(127,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [751,563,1033,487,823,617,761,1523,1667,1531] [7,3,13,5,19,3,17,5,0,3,0,7,0,0,3,17,7,3,3,0,3,0,5,3,5,0,0,3,11,7,0,7,3,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime383 | exact prime277 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_277_383_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,72872757577247837,144115188075855872,72872757577247837,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_277_383_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_277_383_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_383_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,36442033781969167,72057594037927936,36442033781969167,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,36453195343637479,72057594037927936,36453195343637479,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72954292389434797,144115188075855872,72954292389434797,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72958427788182409,144115188075855872,72958427788182409,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_277_383_1531

theorem w127_277_751_823_1523 : Excluded (⟨1523,72958856697845481,144115188075855872,72958856697845481,false⟩ : State) := by
  apply split _ [(1523,1),(823,1),(751,1),(277,1),(139,1),(61,1),(11,1),(3,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_751_823_1667 : Excluded (⟨1667,72962992355319957,144115188075855872,72962992355319957,false⟩ : State) := by
  apply split _ [(1667,1),(823,1),(751,1),(277,1),(127,1),(61,1),(11,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1667 | exact prime823 | exact prime751 | exact prime277 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_277_751_823 : Excluded (⟨823,18251690349231207,36028797018963968,18251690349231207,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(139,1),(127,1),(61,1),(11,1),(3,2)] [1151,1583,1097,1523,1667] [3,5,0,3,5,0,3,7,0,3,5,0,11,7,0,3,11,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1151 7 9 (by decide) (by decide)]
    exact @no_three (⟨1151,2334188399107235473,4611686018427387904,2334188399107235473,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1583 4 99 (by decide) (by decide)]
    exact @no_three (⟨1583,291842685079121219,576460752303423488,291842685079121219,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1097 1 549 (by decide) (by decide)]
    exact @no_three (⟨1097,36470135360849971,72057594037927936,36470135360849971,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @w127_277_751_823_1523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @w127_277_751_823_1667

theorem w127_277_751_761_823 : Excluded (⟨823,36455475999383067,72057594037927936,36455475999383067,false⟩ : State) := by
  apply split _ [(823,1),(761,1),(751,1),(277,1),(139,1),(61,1),(11,1),(3,1)] [1667] [3,5,3,5,3,7,3,11,7,0,3,11,19,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime761 | exact prime751 | exact prime277 | exact prime139 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145734480793696817,288230376151711744,145734480793696817,false⟩ : State) rfl (by decide +kernel)

theorem w127_277_751_761 : Excluded (⟨761,4562471479874187,9007199254740992,4562471479874187,false⟩ : State) := by
  apply split _ [(761,1),(751,1),(277,1),(139,1),(103,1),(61,1),(11,1),(3,1)] [823] [3,13,5,3,5,3,7,3,0,5,11,7,3,19,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime761 | exact prime751 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_277_751_761_823

theorem w127_277_751_1523 : Excluded (⟨1523,9130938323059641,18014398509481984,9130938323059641,false⟩ : State) := by
  apply split _ [(1523,1),(751,1),(277,1),(139,1),(103,1),(61,1),(11,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1523 | exact prime751 | exact prime277 | exact prime139 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

end Core3139HighClosure.Astra47103
