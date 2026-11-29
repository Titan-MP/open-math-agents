import LeafH2W47Batch04
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_277_1663_8191_8863_16381_17791_142327 : Empty ⟨142327,69449163265324584263,2361183241434822606848,1180635775510517932471,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(16381,1),(142327,1)] [312643] [3,281,3,5,7,3,11,3,3,0,3,5,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_142327_312643

theorem sub_43_47_277_1663_8191_8863_16381_17791_312643 : Empty ⟨312643,34724714541872421277,1180591620717411303424,590320147211831161709,false⟩ := by
  apply witness_split _ [(43,1),(8863,1),(16381,1),(17791,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_8863 | exact prime_16381 | exact prime_17791 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_16381_17791 : Empty ⟨17791,8681206402533529679,295147905179352825856,147580508843070004543,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(16381,1),(17791,1)] [131071,142327,312643] [7,3,0,3,7,3,0,3,181,3,7,3,3,7,3,5,3,5,3,7,3,17,3,11,3,0,5,3,83,3,5,7,3,5,3,211,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_131071
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_142327
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_312643

theorem sub_43_47_277_1663_8191_8863_16381_71167_131071 : Empty ⟨131071,4551609487773147767766833,154742504910672534362390528,77377361292143512052036161,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(16381,1),(71167,1),(131071,1)] [] [317,3,7,11,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_71167 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_16381_71167 : Empty ⟨71167,34726289474965078223,1180591620717411303424,590346921074406329791,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(16381,1),(71167,1)] [131071] [0,317,7,3,3,3,3,83,3,7,211] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_71167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_71167_131071

theorem sub_43_47_277_1663_8191_8863_16381_104527_131071 : Empty ⟨131071,142238434359357871378159,4835703278458516698824704,2418053384109083813428703,false⟩ := by
  apply witness_split _ [(43,1),(1663,1),(8863,1),(16381,1),(104527,1),(131071,1)] [] [3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_104527 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_16381_104527 : Empty ⟨104527,1085201412664570129,36893488147419103232,18448424015297692193,false⟩ := by
  apply witness_split _ [(43,1),(1663,1),(8863,1),(16381,1),(104527,1)] [131071] [0,7,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_104527) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_104527_131071

theorem sub_43_47_277_1663_8191_8863_16381_131071 : Empty ⟨131071,8889987196319467445861,302231454903657293676544,151129782337430946579637,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(47,1),(1663,1),(8863,1),(16381,1),(131071,1)] [] [3,11,3,3,7,3,193] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_16381 : Empty ⟨16381,67825737167790491,2305843009213693952,1153037531852438347,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(47,1),(1663,1),(8863,1),(16381,1)] [17791,71167,104527,131071] [3,7,3,0,181,3,7,5,3,7,3,3,5,3,3,17,3,3,5,3,83,7,5,3,211,0,3,0,3,7,3,0,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791
  · rw [take_by_shift _ 71167 9 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_71167
  · rw [take_by_shift _ 104527 4 6533 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_104527
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_131071

theorem sub_43_47_277_1663_8191_8863_17791_131071_142327 : Empty ⟨142327,4551663484583334116416403,154742504910672534362390528,77378279237916679979078851,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8191,1),(8863,1),(131071,1),(142327,1)] [] [11,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863 | exact prime_131071 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_17791_131071 : Empty ⟨131071,568961933113338279210299,19342813113834066795298816,9672352862926750746575083,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8191,1),(8863,1),(17791,1),(131071,1)] [142327] [0,3,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863 | exact prime_17791 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_17791_131071_142327

theorem sub_43_47_277_1663_8191_8863_17791_142327 : Empty ⟨142327,34726701441076470893,1180591620717411303424,590353924498300005181,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8191,1),(8863,1),(142327,1)] [] [3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_17791 : Empty ⟨17791,4340868179180278469,147573952589676412928,73794759046064733973,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8191,1),(8863,1),(17791,1)] [131071,142327] [7,3,0,7,3,0,3,7,3,3,7,3,3,5,3,3,17,3,5,3,83,7,5,3,211] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_17791_131071
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_17791_142327

theorem sub_43_47_277_1663_8191_8863_71167 : Empty ⟨71167,17364204693818384453,590295810358705651712,295191479794912535701,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8191,1),(8863,1),(71167,1)] [] [3,3,83] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863 | exact prime_71167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863 : Empty ⟨8863,33914938840203401,1152921504606846976,576553960283457817,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(47,1),(1663,1),(8191,1),(8863,1)] [11953,16381,17791,71167] [3,7,3,5,3,7,0,3,7,53,3,5,53,3,17,3,3,5,3,83,3,5,3,3,0,3,0,3,7,3,0,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_17791
  · rw [take_by_shift _ 71167 9 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_71167

theorem sub_43_47_277_1663_8191_11953_16381 : Empty ⟨16381,4239232207299521,144115188075855872,72066947524091857,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(11953,1),(16381,1)] [] [3,7,3,181,3,5,3,11,3,5,3,3,5,3,3,17,3,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_11953 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_11953 : Empty ⟨11953,2119745498442731,72057594037927936,36035673473526427,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(8191,1),(11953,1)] [16381] [3,7,3,5,3,0,3,7,53,3,5,3,5,3,53,3,17,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_8191 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_11953_16381

theorem sub_43_47_277_1663_8191_16381_17791_95287 : Empty ⟨95287,2170523693951631797,73786976294838206464,36898902797177740549,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(16381,1),(17791,1),(95287,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_16381 | exact prime_17791 | exact prime_95287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_16381_17791 : Empty ⟨17791,271318309094187941,9223372036854775808,4612411254601194997,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(16381,1),(17791,1)] [95287] [7,3,7,3,181,3,3,5,5,3,3,17,3,3,5,5,3,83,7,3,0,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_16381 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 95287 3 11911 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_16381_17791_95287

theorem sub_43_47_277_1663_8191_16381_71167 : Empty ⟨71167,1085318987314151717,36893488147419103232,18450422784340579189,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(16381,1),(71167,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_16381 | exact prime_71167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_16381 : Empty ⟨16381,2119793432864489,72057594037927936,36036488358696313,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(47,1),(277,1),(1663,1),(16381,1)] [17791,71167] [3,7,3,181,3,3,5,3,5,3,3,17,3,5,5,3,7,3,5,3,0,3,0,7,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_16381_17791
  · rw [take_by_shift _ 71167 9 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_16381_71167

theorem sub_43_47_277_1663_8191_17791 : Empty ⟨17791,135667436041175351,4611686018427387904,2306346412699980967,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(8191,1),(17791,1)] [] [7,3,7,3,3,7,3,5,5,3,3,17,3,5,5,3,7,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_8191 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191 : Empty ⟨8191,1059961419241379,36028797018963968,18019344127103443,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(47,1),(277,1),(1663,1),(8191,1)] [8863,11953,16381,17791] [3,7,0,3,53,3,5,0,3,5,53,3,17,3,5,3,5,3,7,3,3,5,3,0,3,3,7,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_11953
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_16381
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_17791

theorem sub_43_47_277_1663_8863_11953 : Empty ⟨11953,8280332491679,281474976710656,140765652358543,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8863,1),(11953,1)] [] [3,7,5,3,5,3,53,3,5,53,3,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8863_17791 : Empty ⟨17791,529955827027259,18014398509481984,9009249059463403,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(17791,1)] [] [7,7,3,3,5,3,17,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8863 : Empty ⟨8863,4140512616311,140737488355328,70388714477287,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(47,1),(1663,1),(8863,1)] [11953,17791] [3,7,5,3,53,3,53,3,17,3,5,3,3,5,3,0,3,3,7,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8863_11953
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8863_17791

theorem sub_43_47_277_1663_11953 : Empty ⟨11953,258789585941,8796093022208,4399422960997,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(11953,1)] [] [3,7,5,53,3,3,5,53,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_17791 : Empty ⟨17791,16562988162761,562949953421312,281570798766937,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(17791,1)] [] [7,7,3,5,3,3,5,7,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663 : Empty ⟨1663,129405618269,4398046511104,2199895510573,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(47,1),(277,1),(1663,1)] [4447,5503,8191,8863,11953,17791] [23,3,0,3,7,5,3,53,3,5,3,0,3,31,3,53,3,3,3,0,3,5,7,3,59,3,5,3,0,3,0,3,7,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447
  · rw [take_by_shift _ 5503 7 43 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8863
  · rw [take_by_shift _ 11953 1 5977 (by decide) (by decide)]
    exact @sub_43_47_277_1663_11953
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_17791

theorem sub_43_47_277_3613_5503_8191_8863_16381 : Empty ⟨16381,135670833132028199,4611686018427387904,2306404163244479383,false⟩ := by
  apply witness_split _ [(47,1),(3613,1),(5503,1),(8863,1),(16381,1)] [] [3,7,181,5,3,3,7,7,3,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_3613 | exact prime_5503 | exact prime_8863 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_3613_5503_8191_8863 : Empty ⟨8863,67839557669522189,2305843009213693952,1153272480381877213,false⟩ := by
  apply witness_split _ [(47,1),(3613,1),(5503,1),(8191,1),(8863,1)] [16381] [3,7,5,3,0,3,5,3,7,3,7,53,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_3613 | exact prime_5503 | exact prime_8191 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_3613_5503_8191_8863_16381

theorem sub_43_47_277_3613_5503_8191_16381 : Empty ⟨16381,4240191896375021,144115188075855872,72083262238375357,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(3613,1),(5503,1),(16381,1)] [] [3,7,181,3,7,3,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_3613 | exact prime_5503 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_3613_5503_8191 : Empty ⟨8191,2120225372273231,72057594037927936,36043831328644927,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(3613,1),(5503,1),(8191,1)] [8863,16381] [3,7,0,3,5,3,3,7,0,3,53,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_3613 | exact prime_5503 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_3613_5503_8191_8863
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_3613_5503_8191_16381

theorem sub_43_47_277_3613_5503_8863 : Empty ⟨8863,8282207016179,281474976710656,140797519275043,false⟩ := by
  apply witness_split _ [(47,1),(3613,1),(5503,1),(8863,1)] [] [3,5,5,3,3,53,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_3613 | exact prime_5503 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_3613_5503 : Empty ⟨5503,258848171441,8796093022208,4400418914497,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(3613,1),(5503,1)] [8191,8863] [0,3,5,3,5,3,0,3,3,53] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_3613 | exact prime_5503) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_3613_5503_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_3613_5503_8863

theorem sub_43_47_277_3613_8191_8863_16381 : Empty ⟨16381,1060120993036019,36028797018963968,18022056881612323,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(3613,1),(8863,1),(16381,1)] [] [3,7,181,5,7,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_3613 | exact prime_8863 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_3613_8191_8863 : Empty ⟨8863,530092854768209,18014398509481984,9011578531059553,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(3613,1),(8191,1),(8863,1)] [16381] [3,5,0,3,53,3,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_3613 | exact prime_8191 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_3613_8191_8863_16381

theorem sub_43_47_277_3613_8191_16381 : Empty ⟨16381,33132518906801,1125899906842624,563252821415617,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(3613,1),(16381,1)] [] [3,3,3,3,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_3613 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_3613_8191 : Empty ⟨8191,16567270762811,562949953421312,281643602967787,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(3613,1),(8191,1)] [8863,16381] [3,0,3,0,3,53,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_3613 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_3613_8191_8863
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_3613_8191_16381

theorem sub_43_47_277_3613_8863 : Empty ⟨8863,64716500399,2199023255552,1100180506783,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(3613,1),(8863,1)] [] [3,5,3,53,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_3613 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_3613 : Empty ⟨3613,2022618821,68719476736,34384519957,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(3613,1)] [5503,8191,8863] [3,0,3,5,3,3,0,3,53,0,3,3,59,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_3613) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 5503 7 43 (by decide) (by decide)]
    exact @sub_43_47_277_3613_5503
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_3613_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_3613_8863

theorem sub_43_47_277_4447_5503_8191_8863_8893_16381_39103_71143 : Empty ⟨71143,2222608266115617528661,75557863725914323419136,37784340523965497987237,false⟩ := by
  apply witness_split _ [(5503,1),(8863,1),(16381,1),(39103,1),(71143,1)] [] [5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_5503 | exact prime_8863 | exact prime_16381 | exact prime_39103 | exact prime_71143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8863_8893_16381_39103 : Empty ⟨39103,277829938441816997911,9444732965739290427392,4723108953510888964487,false⟩ := by
  apply witness_split _ [(5503,1),(8863,1),(8893,1),(16381,1),(39103,1)] [71143] [3,5,3,0,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_5503 | exact prime_8863 | exact prime_8893 | exact prime_16381 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 71143 3 8893 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_8893_16381_39103_71143

theorem sub_43_47_277_4447_5503_8191_8863_8893_16381_71143 : Empty ⟨71143,34729142280557561057,1180591620717411303424,590395418769478537969,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(5503,1),(8863,1),(16381,1),(71143,1)] [] [3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8863 | exact prime_16381 | exact prime_71143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8863_8893_16381 : Empty ⟨16381,4341203805026473307,147573952589676412928,73800464685450046219,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(5503,1),(8863,1),(8893,1),(16381,1)] [39103,71143] [3,7,3,181,3,5,3,0,5,3,7,3,7,3,17,79,3,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8863 | exact prime_8893 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_8893_16381_39103
  · rw [take_by_shift _ 71143 3 8893 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_8893_16381_71143

theorem sub_43_47_277_4447_5503_8191_8863_8893_39103 : Empty ⟨39103,138923449470540445021,4722366482869645213696,2361698640999187565357,false⟩ := by
  apply witness_split _ [(5503,1),(8191,1),(8863,1),(8893,1),(39103,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_5503 | exact prime_8191 | exact prime_8863 | exact prime_8893 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8863_8893 : Empty ⟨8893,2170734409802322377,73786976294838206464,36902484966639480409,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(5503,1),(8191,1),(8863,1),(8893,1)] [16381,39103] [3,7,3,5,3,5,3,0,3,7,5,3,7,53,3,17,3,79,3,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_5503 | exact prime_8191 | exact prime_8863 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_8893_16381
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_8893_39103

theorem sub_43_47_277_4447_5503_8191_8863_16381_39103 : Empty ⟨39103,138930589930367726269,4722366482869645213696,2361820028816251346573,false⟩ := by
  apply witness_split _ [(4447,1),(5503,1),(8863,1),(16381,1),(39103,1)] [] [7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_5503 | exact prime_8863 | exact prime_16381 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_4447_5503_8191_8863_16381 : Empty ⟨16381,2170845982340349353,73786976294838206464,36904381699785939001,false⟩ := by
  apply witness_split _ [(13,1),(47,1),(4447,1),(5503,1),(8863,1),(16381,1)] [39103] [3,7,181,5,3,3,7,3,5,3,17,79,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13 | exact prime_47 | exact prime_4447 | exact prime_5503 | exact prime_8863 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 39103 6 611 (by decide) (by decide)]
    exact @sub_43_47_277_4447_5503_8191_8863_16381_39103

theorem sub_43_47_277_4447_5503_8191_8863_39103 : Empty ⟨39103,69469535566793360959,2361183241434822606848,1180982104635487136303,false⟩ := by
  apply witness_split _ [(4447,1),(5503,1),(8191,1),(8863,1),(39103,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_5503 | exact prime_8191 | exact prime_8863 | exact prime_39103) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h
end Core3139HeightTwoLeaves
