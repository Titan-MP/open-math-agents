import LeafH2W47Batch05
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_277_4447_5503_8191_8863 : Empty ⟨8863,1085489252264806883,36893488147419103232,18453317288501717011,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(4447,1),(5503,1),(8191,1),(8863,1)] [8893,16381,39103] [3,7,5,3,0,3,5,3,7,0,3,5,53,3,3,79,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_4447 | exact prime_5503 | exact prime_8191 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_8893
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_16381
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_39103

theorem sub_43_47_277_4447_5503_8191_8893_16381_28807 : Empty ⟨28807,1085385726411421871,36893488147419103232,18451557348994171807,false⟩ := by
  apply witness_split _ [(47,1),(5503,1),(8893,1),(16381,1),(28807,1)] [] [7,181,3,7,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_5503 | exact prime_8893 | exact prime_16381 | exact prime_28807) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8893_16381_39103 : Empty ⟨39103,8683165175266084669,295147905179352825856,147613807979523439373,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8893,1),(16381,1),(39103,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8893 | exact prime_16381 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8893_16381 : Empty ⟨16381,135677925532250153,4611686018427387904,2306524734048252601,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(5503,1),(8893,1),(16381,1)] [28807,39103] [3,7,181,5,3,3,7,3,5,3,17,3,5,79,3,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503 | exact prime_8893 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 28807 3 3601 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8893_16381_28807
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8893_16381_39103

theorem sub_43_47_277_4447_5503_8191_8893_28807 : Empty ⟨28807,542725992615588581,18446744073709551616,9226341874465005877,false⟩ := by
  apply witness_split _ [(47,1),(5503,1),(8191,1),(8893,1),(28807,1)] [] [7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_5503 | exact prime_8191 | exact prime_8893 | exact prime_28807) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8893_39103 : Empty ⟨39103,4341847625334503359,147573952589676412928,73811409630686557103,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(8893,1),(39103,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_8893 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8893 : Empty ⟨8893,67843104086115683,2305843009213693952,1153332769463966611,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(5503,1),(8191,1),(8893,1)] [16381,28807,39103] [3,7,5,3,0,3,5,3,7,3,5,53,3,3,3,79,3,0,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8893_16381
  · rw [take_by_shift _ 28807 3 3601 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8893_28807
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8893_39103

theorem sub_43_47_277_4447_5503_8191_16381_28807 : Empty ⟨28807,542753887928887109,18446744073709551616,9226816094791080853,false⟩ := by
  apply witness_split _ [(47,1),(4447,1),(5503,1),(16381,1),(28807,1)] [] [7,181,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_4447 | exact prime_5503 | exact prime_16381 | exact prime_28807) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_16381_39103 : Empty ⟨39103,4342070789880611551,147573952589676412928,73815203427970396367,false⟩ := by
  apply witness_split _ [(277,1),(4447,1),(5503,1),(16381,1),(39103,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_4447 | exact prime_5503 | exact prime_16381 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_16381 : Empty ⟨16381,67846591121321987,2305843009213693952,1153392049062473779,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(4447,1),(5503,1),(16381,1)] [28807,39103] [3,7,181,3,3,5,3,5,3,3,79,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_4447 | exact prime_5503 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 28807 3 3601 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_16381_28807
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_16381_39103

theorem sub_43_47_277_4447_5503_8191_28807 : Empty ⟨28807,271393510532050199,9223372036854775808,4613689679044853383,false⟩ := by
  apply witness_split _ [(47,1),(4447,1),(5503,1),(8191,1),(28807,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_4447 | exact prime_5503 | exact prime_8191 | exact prime_28807) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191 : Empty ⟨8191,33925366453497857,1152921504606846976,576731229709463569,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(4447,1),(5503,1),(8191,1)] [8863,8893,16381,28807] [3,7,0,3,5,3,0,3,0,3,53,3,3,3,79,3,0,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_4447 | exact prime_5503 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8893
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_16381
  · rw [take_by_shift _ 28807 3 3601 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_28807

theorem sub_43_47_277_4447_5503_8863_8893 : Empty ⟨8893,265014578171447,9007199254740992,4505247828914599,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(5503,1),(8863,1),(8893,1)] [] [3,7,5,3,5,3,5,3,53,3,3,79,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8863 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8863 : Empty ⟨8863,132522189264413,4503599627370496,2252877217495021,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(4447,1),(5503,1),(8863,1)] [8893] [3,5,5,3,0,3,53,3,3,79,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_4447 | exact prime_5503 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8863_8893

theorem sub_43_47_277_4447_5503_8893_28807 : Empty ⟨28807,66258819755291,2251799813685248,1126399935839947,false⟩ := by
  apply witness_split _ [(47,1),(5503,1),(8893,1),(28807,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_5503 | exact prime_8893 | exact prime_28807) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8893 : Empty ⟨8893,8282639981213,281474976710656,140804879680621,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(5503,1),(8893,1)] [28807] [3,5,5,3,3,53,3,3,3,79,3,0,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 28807 3 3601 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8893_28807

theorem sub_43_47_277_4447_5503 : Empty ⟨5503,4141785673727,140737488355328,70410356453359,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(4447,1),(5503,1)] [8191,8863,8893] [0,3,5,3,0,3,0,3,3,53,5,3,19,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_4447 | exact prime_5503) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8893

theorem sub_43_47_277_4447_8191_8863_8893_16381_39103 : Empty ⟨39103,2170940823732169891,73786976294838206464,36905994003446888147,false⟩ := by
  apply witness_split _ [(43,1),(8863,1),(8893,1),(16381,1),(39103,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_8863 | exact prime_8893 | exact prime_16381 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_8191_8863_8893_16381 : Empty ⟨16381,33921817847744567,1152921504606846976,576670903411657639,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(8863,1),(8893,1),(16381,1)] [39103] [3,7,181,5,3,5,3,3,5,5,79,3,0,31,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8863 | exact prime_8893 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8863_8893_16381_39103

theorem sub_43_47_277_4447_8191_8863_8893 : Empty ⟨8893,16961944325186237,576460752303423488,288353053528166029,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(8191,1),(8863,1),(8893,1)] [16381] [3,7,5,3,5,3,0,3,53,3,3,5,3,5,3,79,5,3,3,31,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8191 | exact prime_8863 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8863_8893_16381

theorem sub_43_47_277_4447_8191_8863_16381 : Empty ⟨16381,16962816144036893,576460752303423488,288367874448627181,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(4447,1),(8863,1),(16381,1)] [] [3,7,181,5,3,3,5,5,79,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_4447 | exact prime_8863 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_8191_8863 : Empty ⟨8863,8481925830889823,288230376151711744,144192739125126991,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(4447,1),(8191,1),(8863,1)] [8893,16381] [3,5,0,0,3,53,3,3,5,3,3,79,5,3,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_4447 | exact prime_8191 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8863_8893
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8863_16381

theorem sub_43_47_277_4447_8191_8893_16381_28807 : Empty ⟨28807,8481116888186651,288230376151711744,144178987099173067,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(8893,1),(16381,1),(28807,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_8893 | exact prime_16381 | exact prime_28807) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_8191_8893_16381 : Empty ⟨16381,1060176412481693,36028797018963968,18022999012188781,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(8893,1),(16381,1)] [28807] [3,7,181,5,3,3,3,5,7,5,79,0,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_8893 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 28807 3 3601 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8893_16381_28807

theorem sub_43_47_277_4447_8191_8893_28807 : Empty ⟨28807,4240817314641161,144115188075855872,72093894348899737,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(8191,1),(8893,1),(28807,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_8191 | exact prime_8893 | exact prime_28807) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_8191_8893 : Empty ⟨8893,530120566182623,18014398509481984,9012049625104591,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(8191,1),(8893,1)] [16381,28807] [3,5,0,3,53,3,3,3,5,7,3,3,79,3,0,5,3,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_8191 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8893_16381
  · rw [take_by_shift _ 28807 3 3601 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8893_28807

theorem sub_43_47_277_4447_8191_16381 : Empty ⟨16381,530147813595647,18014398509481984,9012512831125999,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(4447,1),(16381,1)] [] [3,3,3,3,3,5,7,79,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_4447 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_8191 : Empty ⟨8191,265090088588117,9007199254740992,4506531505997989,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(4447,1),(8191,1)] [8863,8893,16381] [3,0,0,3,0,3,53,3,3,5,7,3,3,3,5,3,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_4447 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_8893
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191_16381

theorem sub_43_47_277_4447_8863_8893 : Empty ⟨8893,2070802627907,70368744177664,35203644674419,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(8863,1),(8893,1)] [] [3,5,5,53,3,3,5,3,3,5,3,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8863 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_8863 : Empty ⟨8863,1035517742753,35184372088832,17603801626801,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(4447,1),(8863,1)] [8893] [3,5,0,3,53,3,3,3,5,3,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_4447 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8863_8893

theorem sub_43_47_277_4447_8893 : Empty ⟨8893,64719883553,2199023255552,1100238020401,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(8893,1)] [] [3,5,3,53,3,3,3,3,5,3,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447 : Empty ⟨4447,32363580587,1099511627776,550180869979,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(277,1),(4447,1)] [5503,8191,8863,8893] [0,3,0,3,0,3,3,53,0,3,59,3,5,3,19,3,3,5,17,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 5503 7 43 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_4447_8893

theorem sub_43_47_277_5503_8191_8863_16381_17791 : Empty ⟨17791,8684848408324073609,295147905179352825856,147642422941509251353,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(5503,1),(8863,1),(16381,1),(17791,1)] [] [7,181,3,3,79,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8863 | exact prime_16381 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_5503_8191_8863_16381 : Empty ⟨16381,67854191937330461,2305843009213693952,1153521262934617837,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(47,1),(5503,1),(8863,1),(16381,1)] [17791] [3,5,3,3,79,3,0,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8863 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191_8863_16381_17791

theorem sub_43_47_277_5503_8191_8863_17791 : Empty ⟨17791,4342689293241101699,147573952589676412928,73825717985098728883,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(5503,1),(8191,1),(8863,1),(17791,1)] [] [3,3,79,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8191 | exact prime_8863 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_5503_8191_8863 : Empty ⟨8863,33929167093503071,1152921504606846976,576795840589552207,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(47,1),(5503,1),(8191,1),(8863,1)] [16381,17791] [3,5,0,5,3,53,3,3,79,5,3,3,0,3,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8191 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191_8863_16381
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191_8863_17791

theorem sub_43_47_277_5503_8191_16381_17791 : Empty ⟨17791,271432134616469411,9223372036854775808,4614346288479979987,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(5503,1),(16381,1),(17791,1)] [] [3,3,3,79,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_5503_8191_16381 : Empty ⟨16381,2120682744741119,72057594037927936,36051606660599023,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(47,1),(277,1),(5503,1),(16381,1)] [17791] [3,3,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191_16381_17791

theorem sub_43_47_277_5503_8191_17791 : Empty ⟨17791,135724352276631521,4611686018427387904,2307313988702735857,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(5503,1),(8191,1),(17791,1)] [] [3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_5503_8191 : Empty ⟨8191,1060406102324309,36028797018963968,18026903739513253,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(47,1),(277,1),(5503,1),(8191,1)] [8863,16381,17791] [3,0,5,3,0,3,53,3,3,5,3,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191_8863
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191_16381
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191_17791

theorem sub_43_47_277_5503_8863_17791 : Empty ⟨17791,530178158129789,18014398509481984,9013028688206413,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(5503,1),(8863,1),(17791,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8863 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_5503_8863 : Empty ⟨8863,4142249675681,140737488355328,70418244486577,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(47,1),(5503,1),(8863,1)] [17791] [3,5,5,53,3,5,3,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8863_17791

theorem sub_43_47_277_5503 : Empty ⟨5503,129459907499,4398046511104,2200818427483,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(47,1),(277,1),(5503,1)] [8191,8863] [0,3,5,0,3,53,5,3,19,3,5,3,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_5503) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_5503_8863

theorem sub_43_47_277_8191_8863_11953_16381 : Empty ⟨16381,1060325703608249,36028797018963968,18025536961340233,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(8863,1),(11953,1),(16381,1)] [] [3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_8863 | exact prime_11953 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_8191_8863_11953 : Empty ⟨11953,530195216302739,18014398509481984,9013318677146563,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(8191,1),(8863,1),(11953,1)] [16381] [3,5,0,53,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_8191 | exact prime_8863 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_8191_8863_11953_16381

theorem sub_43_47_277_8191_8863_16381_17791 : Empty ⟨17791,67862707897135229,2305843009213693952,1153666034251298893,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(8863,1),(16381,1),(17791,1)] [] [3,5,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8863 | exact prime_16381 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_8191_8863_16381 : Empty ⟨16381,530207205761441,18014398509481984,9013522497944497,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(43,1),(47,1),(8863,1),(16381,1)] [17791] [3,5,5,3,31,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8863 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_8191_8863_16381_17791

theorem sub_43_47_277_8191_8863_17791 : Empty ⟨17791,33933425333339519,1152921504606846976,576868230666771823,false⟩ := by
  apply witness_split _ [(13,1),(43,1),(47,1),(8191,1),(8863,1),(17791,1)] [] [5,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8191 | exact prime_8863 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_8191_8863 : Empty ⟨8863,265119786483851,9007199254740992,4507036370225467,false⟩ := by
  apply witness_split _ [(139,1),(13,1),(43,1),(47,1),(8191,1),(8863,1)] [11953,16381,17791] [3,5,0,53,3,3,3,5,3,3,31,3,0,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_13 | exact prime_43 | exact prime_47 | exact prime_8191 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_8191_8863_11953
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_8191_8863_16381
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_8191_8863_17791

theorem sub_43_47_277_8191_11953_16381 : Empty ⟨16381,33138916833971,1125899906842624,563361586177507,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(277,1),(11953,1),(16381,1)] [] [3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_277 | exact prime_11953 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h
end Core3139HeightTwoLeaves
