import HighAstra47103WPrimes

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_191_751_823 : Excluded (⟨823,583109659544812653,1152921504606846976,583109659544812653,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(191,1),(139,2),(127,1),(61,1),(11,1),(3,1)] [1523,1667] [3,5,3,5,3,7,3,5,0,11,7,0,3,5,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime191 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2330908166631888899,4611686018427387904,2330908166631888899,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2331040293671948903,4611686018427387904,2331040293671948903,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_751 : Excluded (⟨751,72977272093700733,144115188075855872,72977272093700733,false⟩ : State) := by
  apply split _ [(751,1),(191,1),(139,2),(127,1),(103,1),(61,1),(11,1),(3,1)] [823,761,1523,1667] [3,13,5,3,5,3,7,3,0,3,5,5,0,0,11,7,0,7,3,5,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,145763002790830073,288230376151711744,145763002790830073,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,291717546978231539,576460752303423488,291717546978231539,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,291734082926136983,576460752303423488,291734082926136983,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_1033 : Excluded (⟨1033,9125471743468449,18014398509481984,9125471743468449,false⟩ : State) := by
  apply split _ [(1033,1),(191,1),(139,2),(127,1),(103,1),(61,1),(3,1)] [1523] [5,7,5,0,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36477935604468367,72057594037927936,36477935604468367,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_487_751_823 : Excluded (⟨823,4655318101611864951,9223372036854775808,4655318101611864951,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(191,1),(139,2),(127,1),(11,1),(3,1)] [2111,1523,1667] [3,23,5,3,5,0,5,3,0,11,3,7,0,3,5,29,7,3,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime191 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,297799288257655967017,590295810358705651712,297799288257655967017,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,18609053723766063833,36893488147419103232,18609053723766063833,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,18610108574069493701,36893488147419103232,18610108574069493701,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_487_751 : Excluded (⟨751,582621828026758311,1152921504606846976,582621828026758311,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(191,1),(139,2),(127,1),(103,1),(11,1),(3,1)] [823,761,1523,1667] [3,23,13,5,3,5,0,3,5,5,3,0,0,11,7,0,7,3,5,7,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,1163714464903840091,2305843009213693952,1163714464903840091,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2328958120957356713,4611686018427387904,2328958120957356713,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2329090137459487061,4611686018427387904,2329090137459487061,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_487_1033 : Excluded (⟨1033,72854176050313683,144115188075855872,72854176050313683,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(191,1),(139,2),(127,1),(103,1),(3,1)] [1523,1667] [5,3,5,0,11,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,291225485891411389,576460752303423488,291225485891411389,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,291241993946937433,576460752303423488,291241993946937433,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_487_823_1033 : Excluded (⟨1033,582126086304933603,1152921504606846976,582126086304933603,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(191,1),(139,2),(127,1),(3,1)] [1523,1667] [23,5,3,0,11,0,3,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime191 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2326976455229432749,4611686018427387904,2326976455229432749,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2327108359401257353,4611686018427387904,2327108359401257353,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_487_823 : Excluded (⟨823,291344807957067447,576460752303423488,291344807957067447,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(191,1),(139,2),(127,1),(47,1),(11,1),(3,1)] [1033,1523,1667] [3,23,5,3,5,3,7,0,5,3,0,11,7,0,3,5,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime191 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_487_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,1164614547292949401,2305843009213693952,1164614547292949401,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,1164680563224056197,2305843009213693952,1164680563224056197,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_487 : Excluded (⟨487,36462351421115367,72057594037927936,36462351421115367,false⟩ : State) := by
  apply split _ [(487,1),(191,1),(139,2),(127,1),(103,1),(47,1),(11,1),(3,1)] [751,563,1033,823,617,761,1523,1667] [7,3,13,5,19,3,17,5,0,3,0,7,0,0,3,0,5,3,5,0,0,3,11,7,0,7,3,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_191_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,145590807447432281,288230376151711744,145590807447432281,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,72806701704945571,144115188075855872,72806701704945571,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,72829001132464027,144115188075855872,72829001132464027,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145753703974694761,288230376151711744,145753703974694761,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145761965992804117,288230376151711744,145761965992804117,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_823_1033 : Excluded (⟨1033,72915177134704209,144115188075855872,72915177134704209,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(191,1),(139,2),(127,1),(61,1),(3,1)] [1523,1667] [5,7,0,11,0,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime191 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,291469330121140447,576460752303423488,291469330121140447,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,291485851998925459,576460752303423488,291485851998925459,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_823 : Excluded (⟨823,36492881489488941,72057594037927936,36492881489488941,false⟩ : State) := by
  apply split _ [(823,1),(191,1),(139,2),(127,1),(61,1),(47,1),(11,1),(3,1)] [1033,1523,1667] [3,5,3,5,3,7,0,3,7,3,5,0,11,7,0,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime191 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,145875744116776003,288230376151711744,145875744116776003,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,145884013052705191,288230376151711744,145884013052705191,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_751_1951 : Excluded (⟨1951,4651360800304564929,9223372036854775808,4651360800304564929,false⟩ : State) := by
  apply split _ [(1951,1),(751,1),(277,1),(191,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [2111] [23,0,7,3,3,3,29,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime751 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,297546140892210198943,590295810358705651712,297546140892210198943,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_751_823_1951 : Excluded (⟨1951,37165727559715115889,73786976294838206464,37165727559715115889,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(751,1),(277,1),(191,1),(139,1),(127,1),(11,1),(3,1)] [2111] [23,5,0,3,3,3,29,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime751 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,2377480329653291201263,4722366482869645213696,2377480329653291201263,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_751_823_2683 : Excluded (⟨2683,4646365362411614367,9223372036854775808,4646365362411614367,false⟩ : State) := by
  apply split _ [(2683,1),(823,1),(751,1),(277,1),(191,1),(139,1),(127,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime2683 | exact prime823 | exact prime751 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_191_277_751_823 : Excluded (⟨823,1162024285567720179,2305843009213693952,1162024285567720179,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(277,1),(191,1),(139,1),(127,1),(61,1),(11,1),(3,1)] [2111,1951,2683,1523,1667] [3,23,5,3,5,0,3,0,7,3,0,5,3,0,3,11,3,7,0,3,5,29,3,5,11,19,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,74334341419195675693,147573952589676412928,74334341419195675693,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_191_277_751_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2683 2 671 (by decide) (by decide)]
    exact @w127_191_277_751_823_2683
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4645047209762828957,9223372036854775808,4645047209762828957,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4645310513288703929,9223372036854775808,4645310513288703929,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_751 : Excluded (⟨751,145429527841403619,288230376151711744,145429527841403619,false⟩ : State) := by
  apply split _ [(751,1),(277,1),(191,1),(139,1),(127,1),(103,1),(61,1),(11,1),(3,1)] [2111,1951,823,761,1523,1667] [3,23,13,5,3,5,0,3,0,7,3,0,3,5,3,5,3,0,0,11,3,7,0,7,3,5,29,3,5,11,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,9303082826460698173,18446744073709551616,9303082826460698173,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_191_277_751_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_277_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,290477350885323239,576460752303423488,290477350885323239,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,581336406568130477,1152921504606846976,581336406568130477,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,581369359500287369,1152921504606846976,581369359500287369,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_1033_1951 : Excluded (⟨1951,581631244003706037,1152921504606846976,581631244003706037,false⟩ : State) := by
  apply split _ [(1951,1),(1033,1),(277,1),(191,1),(139,1),(127,1),(103,1),(3,1)] [] [23,3,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1033 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_191_277_1033 : Excluded (⟨1033,18185292611084607,36028797018963968,18185292611084607,false⟩ : State) := by
  apply split _ [(1033,1),(277,1),(191,1),(139,1),(127,1),(103,1),(61,1),(3,1)] [1951,1523,1667] [23,5,0,7,3,5,3,0,11,0,3,5,3,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_191_277_1033_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,72693440017537681,144115188075855872,72693440017537681,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,72697560629923357,144115188075855872,72697560629923357,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_487_751_823 : Excluded (⟨823,9277144706089831593,18446744073709551616,9277144706089831593,false⟩ : State) := by
  apply split _ [(823,1),(751,1),(487,1),(277,1),(191,1),(139,1),(127,1),(11,1),(3,1)] [2111,1523,1667,3323] [3,23,5,37,3,5,5,0,5,3,0,11,3,11,3,7,0,5,3,3,5,5,29,3,5,11,0,7,3,23,19,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime751 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,593456135592594984631,1180591620717411303424,593456135592594984631,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,37084229363188486919,73786976294838206464,37084229363188486919,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,37086331474944242843,73786976294838206464,37086331474944242843,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @no_three (⟨3323,37097414991981360269,73786976294838206464,37097414991981360269,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_487_751 : Excluded (⟨751,1161052132110878073,2305843009213693952,1161052132110878073,false⟩ : State) := by
  apply split _ [(751,1),(487,1),(277,1),(191,1),(139,1),(127,1),(103,1),(11,1),(3,1)] [2111,823,761,1523,1667] [3,23,13,5,37,3,5,5,0,0,3,5,7,3,5,3,0,0,11,3,11,3,7,0,3,7,3,5,5,29,3,5,11,7,3,23,19,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime751 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,74272153057153442791,147573952589676412928,74272153057153442791,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_277_487_751_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,2319056883297580613,4611686018427387904,2319056883297580613,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4641161147519336759,9223372036854775808,4641161147519336759,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4641424230764589323,9223372036854775808,4641424230764589323,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_487_1033 : Excluded (⟨1033,145184221337675469,288230376151711744,145184221337675469,false⟩ : State) := by
  apply split _ [(1033,1),(487,1),(277,1),(191,1),(139,1),(127,1),(103,1),(3,1)] [1523,1667] [23,5,3,5,7,3,0,11,3,0,3,5,29,3,5,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,580355824402309027,1152921504606846976,580355824402309027,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,580388721750371719,1152921504606846976,580388721750371719,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_487_823_1033 : Excluded (⟨1033,1160064215154436029,2305843009213693952,1160064215154436029,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(487,1),(277,1),(191,1),(139,1),(127,1),(3,1)] [1523,1667] [23,5,37,3,0,11,11,3,0,3,5,5,29,3,5,11,3,23,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,4637212072651459507,9223372036854775808,4637212072651459507,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,4637474932044232279,9223372036854775808,4637474932044232279,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_487_823 : Excluded (⟨823,580593610101494121,1152921504606846976,580593610101494121,false⟩ : State) := by
  apply split _ [(823,1),(487,1),(277,1),(191,1),(139,1),(127,1),(47,1),(11,1),(3,1)] [2111,1033,1523,1667] [3,23,5,37,3,5,5,0,3,31,7,5,0,3,5,3,0,11,3,11,3,7,0,3,3,5,5,29,3,5,11,7,3,23,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,37140397300734972407,73786976294838206464,37140397300734972407,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_277_487_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,2320850572662927943,4611686018427387904,2320850572662927943,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,2320982129590385371,4611686018427387904,2320982129590385371,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_487 : Excluded (⟨487,72662383767258681,144115188075855872,72662383767258681,false⟩ : State) := by
  apply split _ [(487,1),(277,1),(191,1),(139,1),(127,1),(103,1),(47,1),(11,1),(3,1)] [2111,751,563,1033,823,617,761,1523,1667] [7,3,23,13,5,19,3,17,5,0,0,3,0,7,5,0,3,0,3,0,5,7,3,3,5,3,0,0,3,11,3,7,0,7,3,5,29,7,3,5,11,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime487 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,4648190670687365927,9223372036854775808,4648190670687365927,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_191_277_487_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,290134199013947783,576460752303423488,290134199013947783,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_277_487_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_277_487_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,145089614188992253,288230376151711744,145089614188992253,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,145134052616493061,288230376151711744,145134052616493061,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,290458820151010423,576460752303423488,290458820151010423,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,290475284748249931,576460752303423488,290475284748249931,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_1951 : Excluded (⟨1951,291097147289366913,576460752303423488,291097147289366913,false⟩ : State) := by
  apply split _ [(1951,1),(277,1),(191,1),(139,1),(127,1),(103,1),(47,1),(11,1),(3,1)] [2111] [23,0,3,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,18621396300844047071,36893488147419103232,18621396300844047071,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_823_1033_1951 : Excluded (⟨1951,4647403046748058917,9223372036854775808,4647403046748058917,false⟩ : State) := by
  apply split _ [(1951,1),(1033,1),(823,1),(277,1),(191,1),(139,1),(127,1),(3,1)] [] [23,3,3,29,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime1033 | exact prime823 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_191_277_823_1033 : Excluded (⟨1033,145305784649734287,288230376151711744,145305784649734287,false⟩ : State) := by
  apply split _ [(1033,1),(823,1),(277,1),(191,1),(139,1),(127,1),(61,1),(3,1)] [1951,1523,1667] [23,5,0,7,3,0,11,3,0,3,5,29,3,5,11,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1033 | exact prime823 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime61 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_191_277_823_1033_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,580841758586733121,1152921504606846976,580841758586733121,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,580874683479873037,1152921504606846976,580874683479873037,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_823_1951 : Excluded (⟨1951,2325950992418922033,4611686018427387904,2325950992418922033,false⟩ : State) := by
  apply split _ [(1951,1),(823,1),(277,1),(191,1),(139,1),(127,1),(47,1),(11,1),(3,1)] [2111] [23,0,5,3,3,3,29,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1951 | exact prime823 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,148790380151404376111,295147905179352825856,148790380151404376111,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277_823 : Excluded (⟨823,72723224263226163,144115188075855872,72723224263226163,false⟩ : State) := by
  apply split _ [(823,1),(277,1),(191,1),(139,1),(127,1),(61,1),(47,1),(11,1),(3,1)] [2111,1033,1951,1523,1667] [3,23,5,3,5,0,3,7,5,0,3,3,0,7,3,5,3,0,11,3,7,0,3,5,29,3,5,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime823 | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,4652082618777891821,9223372036854775808,4652082618777891821,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_277_823_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_191_277_823_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,290702022448539229,576460752303423488,290702022448539229,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,290718500831649913,576460752303423488,290718500831649913,false⟩ : State) rfl (by decide +kernel)

theorem w127_191_277 : Excluded (⟨277,9101448480087843,18014398509481984,9101448480087843,false⟩ : State) := by
  apply split _ [(277,1),(191,1),(139,1),(127,1),(103,1),(61,1),(47,1),(11,1),(3,1)] [383,2111,751,281,563,1033,487,1951,823,617,761,1523,1667] [7,3,23,0,13,5,3,19,3,17,5,0,3,0,3,0,0,7,0,3,0,3,0,5,17,7,3,3,0,3,0,5,3,5,3,0,0,3,11,7,0,3,7,3,5,7,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime277 | exact prime191 | exact prime139 | exact prime127 | exact prime103 | exact prime61 | exact prime47 | exact prime11 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 383 7 3 (by decide) (by decide)]
    exact @no_three (⟨383,1161951589291214623,2305843009213693952,1161951589291214623,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 2111 6 33 (by decide) (by decide)]
    exact @no_three (⟨2111,582216901256528381,1152921504606846976,582216901256528381,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @w127_191_277_751
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 281 1 141 (by decide) (by decide)]
    exact @no_three (⟨281,18138347680175063,36028797018963968,18138347680175063,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @no_three (⟨563,36341244640350749,72057594037927936,36341244640350749,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1033 1 517 (by decide) (by decide)]
    exact @w127_191_277_1033
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @w127_191_277_487
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @w127_191_277_1951
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @w127_191_277_823
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @no_three (⟨617,18173442434350159,36028797018963968,18173442434350159,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @no_three (⟨761,18179008643954983,36028797018963968,18179008643954983,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @no_three (⟨1523,36381905604130669,72057594037927936,36381905604130669,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @no_three (⟨1667,36383967904811593,72057594037927936,36383967904811593,false⟩ : State) rfl (by decide +kernel)

end Core3139HighClosure.Astra47103
