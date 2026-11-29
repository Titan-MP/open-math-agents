import HighAstra47103W000

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_191 : Excluded (⟨191,4567152847408701,9007199254740992,4567152847408701,false⟩ : State) := by
  apply split _ [(191,1),(139,2),(127,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [383,263,751,281,563,1033,487,823,617,761,1523,277] [3,7,3,0,13,5,3,19,3,0,17,5,3,0,3,0,0,7,0,3,0,3,5,17,7,3,5,3,0,0,5,11,3,5,0,0,0,3,11,7,3,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,583073180185844161,1152921504606846976,583073180185844161,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 263 3 33 (by decide) (by decide)]
    exact @no_three (⟨263,36398824208136011,72057594037927936,36398824208136011,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_191_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,9101914539871241,18014398509481984,9101914539871241,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,18236220234688643,36028797018963968,18236220234688643,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_191_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,9119525264890513,18014398509481984,9119525264890513,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,9122318417002681,18014398509481984,9122318417002681,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18256624111820083,36028797018963968,18256624111820083,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 277 1 139 (by decide) (by decide)]
    exact @w127_191_277

theorem w127_383_751_823_1531 : Excluded (⟨1531,4674036066822555873,9223372036854775808,4674036066822555873,false⟩ : State) := by
  apply split _ [(1531,1),(823,1),(751,1),(139,2),(127,1),(61,1),(11,1),(3,1)] [] [5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime823 | exact prime751 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_383_751_823 : Excluded (⟨823,1169272249244310189,2305843009213693952,1169272249244310189,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(383,1),(139,2),(127,1),(61,1),(11,1),(3,1)] [1523,1531] [3,5,3,5,3,7,3,5,0,11,7,0,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime383 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4674020040942478787,9223372036854775808,4674020040942478787,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_383_751_823_1531

theorem w127_383_751 : Excluded (⟨751,146336624146007229,288230376151711744,146336624146007229,false⟩ : State) := by
  apply split _ [(751,1),(383,1),(139,2),(127,1),(103,1),(61,1),(11,1),(3,1)] [823,761] [3,13,3,5,3,3,0,5,5,0,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime383 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_383_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,292289162664334649,576460752303423488,292289162664334649,false⟩ : State) rfl (by decide +kernel)

theorem w127_383_1033 : Excluded (⟨1033,18298720825907937,36028797018963968,18298720825907937,false⟩ : State) := by
  apply split _ [(1033,1),(383,1),(139,2),(127,1),(103,1),(61,1),(3,1)] [] [5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime383 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_383_487_751_823_1531 : Excluded (⟨1531,37315664992501388691,73786976294838206464,37315664992501388691,false⟩ : State) := by
  apply split _ [(1531,1),(823,1),(751,1),(487,1),(139,2),(127,1),(11,1),(3,1)] [1667] [5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime823 | exact prime751 | exact prime487 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,149173173962829292441,295147905179352825856,149173173962829292441,false⟩ : State) rfl (by decide +kernel)

theorem w127_383_487_751_823 : Excluded (⟨823,9335009596425886263,18446744073709551616,9335009596425886263,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(383,1),(139,2),(127,1),(11,1),(3,1)] [1523,1667,1531] [3,5,3,5,5,0,11,7,0,0,7,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime383 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,37315537048180117529,73786976294838206464,37315537048180117529,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,37317652271563435013,73786976294838206464,37317652271563435013,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_383_487_751_823_1531

theorem w127_383_487_751_1531 : Excluded (⟨1531,4670125752402968451,9223372036854775808,4670125752402968451,false⟩ : State) := by
  apply split _ [(1531,1),(751,1),(487,1),(139,2),(127,1),(103,1),(11,1),(3,1)] [1667] [5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime751 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18669303667279972201,36893488147419103232,18669303667279972201,false⟩ : State) rfl (by decide +kernel)

theorem w127_383_487_751 : Excluded (⟨751,1168294032116483943,2305843009213693952,1168294032116483943,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(383,1),(139,2),(127,1),(103,1),(11,1),(3,1)] [823,761,1523,1667,1531] [3,13,5,3,5,0,3,5,5,0,0,11,7,0,3,0,7,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime383 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_383_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,2333521675697229083,4611686018427387904,2333521675697229083,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4670109739930196969,9223372036854775808,4670109739930196969,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4670374464120332693,9223372036854775808,4670374464120332693,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_383_487_751_1531

theorem w127_383_487_1033 : Excluded (⟨1033,146089787577330579,288230376151711744,146089787577330579,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(383,1),(139,2),(127,1),(103,1),(3,1)] [] [5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime383 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_383_487_823_1033_1531 : Excluded (⟨1531,4666152032109179823,9223372036854775808,4666152032109179823,false⟩ : State) := by
  apply split _ [(1531,1),(1033,1),(823,1),(487,1),(139,2),(127,1),(3,1)] [1667] [5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime1033 | exact prime823 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18653418315410078573,36893488147419103232,18653418315410078573,false⟩ : State) rfl (by decide +kernel)

theorem w127_383_487_823_1033 : Excluded (⟨1033,1167299953166437539,2305843009213693952,1167299953166437539,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(383,1),(139,2),(127,1),(3,1)] [1523,1531] [5,0,11,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime383 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4666136033261113837,9223372036854775808,4666136033261113837,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_383_487_823_1033_1531

theorem w127_383_487_823_1531 : Excluded (⟨1531,2335334560116598227,4611686018427387904,2335334560116598227,false⟩ : State) := by
  apply split _ [(1531,1),(823,1),(487,1),(139,2),(127,1),(47,1),(11,1),(3,1)] [1667] [5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1531 | exact prime823 | exact prime487 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9335737917780261977,18446744073709551616,9335737917780261977,false⟩ : State) rfl (by decide +kernel)

theorem w127_383_487_823 : Excluded (⟨823,584214981400821111,1152921504606846976,584214981400821111,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(383,1),(139,2),(127,1),(47,1),(11,1),(3,1)] [1033,1523,1531] [3,5,3,5,3,7,0,5,0,11,7,0,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime383 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_383_487_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2335326552948689113,4611686018427387904,2335326552948689113,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @w127_383_487_823_1531

theorem w127_383_487 : Excluded (⟨487,73115605205692071,144115188075855872,73115605205692071,false⟩ : State) := by
  apply split _ [(487,1),(383,1),(139,2),(127,1),(103,1),(47,1),(11,1),(3,1)] [751,563,1033,823,617,761] [7,3,13,19,3,17,5,0,3,0,7,0,0,0,5,3,5,0,3,11,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime383 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_383_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,291943870431238553,576460752303423488,291943870431238553,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_383_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_383_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,145994590329812323,288230376151711744,145994590329812323,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,146039305935778651,288230376151711744,146039305935778651,false⟩ : State) rfl (by decide +kernel)

theorem w127_383_823_1033 : Excluded (⟨1033,146212109123516817,288230376151711744,146212109123516817,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(383,1),(139,2),(127,1),(61,1),(3,1)] [] [11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime383 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_383_823 : Excluded (⟨823,73176825185729133,144115188075855872,73176825185729133,false⟩ : State) := by
  apply split _ [(823,1),(383,1),(139,2),(127,1),(61,1),(47,1),(11,1),(3,1)] [1033] [3,3,5,7,0,3,3,5,11,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime383 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_383_823_1033

theorem w127_383 : Excluded (⟨383,9158217489830013,18014398509481984,9158217489830013,false⟩ : State) := by
  apply split _ [(383,1),(139,2),(127,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [751,563,1033,487,823,617,761] [7,3,13,19,17,5,0,0,7,0,0,3,17,3,0,0,5,3,5,0,3,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime383 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_383_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,36567918062229059,72057594037927936,36567918062229059,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_383_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_383_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_383_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,18286796735356369,36028797018963968,18286796735356369,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,18292397663413753,36028797018963968,18292397663413753,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_751_1951 : Excluded (⟨1951,145532604918657993,288230376151711744,145532604918657993,false⟩ : State) := by
  apply split _ [(1951,1),(751,1),(139,2),(131,1),(127,1),(103,1),(3,1)] [] [23,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime751 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_751_823_1951 : Excluded (⟨1951,1162847901437432313,2305843009213693952,1162847901437432313,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(751,1),(139,2),(131,1),(127,1),(3,1)] [] [23,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime751 | exact prime139 | exact prime131 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_751_823 : Excluded (⟨823,36357622751247243,72057594037927936,36357622751247243,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(139,2),(131,1),(127,1),(61,1),(3,1)] [1951,1523,1571,1667] [3,23,5,3,0,7,5,3,0,3,5,0,11,7,0,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime139 | exact prime131 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_751_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145335064173620869,288230376151711744,145335064173620869,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,145337977969998521,288230376151711744,145337977969998521,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145343302461220993,288230376151711744,145343302461220993,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_751 : Excluded (⟨751,4550224961577723,9007199254740992,4550224961577723,false⟩ : State) := by
  apply split _ [(751,1),(139,2),(131,1),(127,1),(103,1),(61,1),(3,1)] [1951,823,761,1523,1571,1667] [3,13,5,3,0,7,0,3,5,5,0,0,3,5,0,11,7,0,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_131_751_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,9088507075487263,18014398509481984,9088507075487263,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18188956998642709,36028797018963968,18188956998642709,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,18189321665747081,36028797018963968,18189321665747081,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18189988035851473,36028797018963968,18189988035851473,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487_751_823 : Excluded (⟨823,290264955407498481,576460752303423488,290264955407498481,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(139,2),(131,1),(127,1),(3,1)] [1523,1571,1667] [3,23,5,5,3,0,3,5,0,11,3,7,0,7,3,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime139 | exact prime131 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1160297971353333823,2305843009213693952,1160297971353333823,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,1160321233957201307,2305843009213693952,1160321233957201307,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1160363742600239731,2305843009213693952,1160363742600239731,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487_751 : Excluded (⟨751,36327205840792641,72057594037927936,36327205840792641,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(139,2),(131,1),(127,1),(103,1),(3,1)] [823,761,1523,1571,1667] [3,23,13,5,0,3,5,5,3,0,0,3,5,5,0,11,3,7,0,7,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,72559064684627821,144115188075855872,72559064684627821,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145213476366213103,288230376151711744,145213476366213103,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,145216387724898827,288230376151711744,145216387724898827,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145221707761633891,288230376151711744,145221707761633891,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487_823 : Excluded (⟨823,18165716250535857,36028797018963968,18165716250535857,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(139,2),(131,1),(127,1),(47,1),(3,1)] [1523,1571,1667] [3,23,5,3,7,5,5,3,0,3,5,0,11,3,7,0,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime139 | exact prime131 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72615185956866431,144115188075855872,72615185956866431,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,72616641805577179,144115188075855872,72616641805577179,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72619302133437107,144115188075855872,72619302133437107,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487_523_751_823 : Excluded (⟨823,1158844058611616073,2305843009213693952,1158844058611616073,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(523,1),(487,1),(139,2),(127,1),(3,1)] [1523,1667,3137] [3,23,5,37,5,3,0,11,11,3,7,0,5,7,3,5,23,5,3,0,19,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4632334648990790759,9223372036854775808,4632334648990790759,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4632597231907827323,9223372036854775808,4632597231907827323,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,2316949529550439529,4611686018427387904,2316949529550439529,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487_523_751 : Excluded (⟨751,145031516448355353,288230376151711744,145031516448355353,false⟩ : State) := by
  apply split _ [(751,1),(523,1),(487,1),(139,2),(127,1),(103,1),(3,1)] [823,761,1523,1667,3137] [3,23,13,5,37,0,3,5,7,5,3,0,0,11,11,3,7,0,7,3,23,5,3,0,19,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_487_523_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,289682372748552293,576460752303423488,289682372748552293,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,579745405645262999,1152921504606846976,579745405645262999,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,579778268391866603,1152921504606846976,579778268391866603,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3137 1 1569 (by decide) (by decide)]
    exact @no_three (⟨3137,289970597258438969,576460752303423488,289970597258438969,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487_523_823 : Excluded (⟨823,72524195412444681,144115188075855872,72524195412444681,false⟩ : State) := by
  apply split _ [(823,1),(523,1),(487,1),(139,2),(127,1),(47,1),(3,1)] [1523,1667] [3,23,5,37,3,31,7,5,5,3,0,11,11,3,7,0,7,3,23,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,289906429430848423,576460752303423488,289906429430848423,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,289922862715935931,576460752303423488,289922862715935931,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487_523 : Excluded (⟨523,9076539644570841,18014398509481984,9076539644570841,false⟩ : State) := by
  apply split _ [(523,1),(487,1),(139,2),(127,1),(103,1),(47,1),(3,1)] [751,563,823,617,761,1523,1667] [3,23,13,5,0,3,0,7,5,0,3,0,5,7,5,3,0,0,3,11,3,7,0,7,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_487_523_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,36241785956690663,72057594037927936,36241785956690663,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_487_523_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,18123705374434333,36028797018963968,18123705374434333,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,18129256350442021,36028797018963968,18129256350442021,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36282335639583703,72057594037927936,36282335639583703,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36284392296162091,72057594037927936,36284392296162091,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_487 : Excluded (⟨487,2273473601221377,4503599627370496,2273473601221377,false⟩ : State) := by
  apply split _ [(487,1),(139,2),(131,1),(127,1),(103,1),(47,1),(3,1)] [751,563,823,617,761,1523,523,1571,1667] [7,3,23,13,5,0,3,0,7,0,3,0,5,3,5,3,0,0,0,3,5,5,0,3,11,7,0,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime139 | exact prime131 | exact prime127 | exact prime103 | exact prime47 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_131_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,9077770478635711,18014398509481984,9077770478635711,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_131_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,4539589682697701,9007199254740992,4539589682697701,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,4540980080129837,9007199254740992,4540980080129837,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,9087927282572591,18014398509481984,9087927282572591,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 523 2 131 (by decide) (by decide)]
    exact @w127_131_487_523
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1571 2 393 (by decide) (by decide)]
    exact @no_three (⟨1571,9088109484780619,18014398509481984,9088109484780619,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,9088442429822627,18014398509481984,9088442429822627,false⟩ : State) rfl (by decide +kernel)

end Core3139HighClosure.Astra47103
