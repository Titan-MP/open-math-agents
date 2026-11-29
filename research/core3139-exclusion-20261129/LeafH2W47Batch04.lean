import LeafH2W47Batch03
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_277_1663_5503_8191_131071 : Empty ⟨131071,17779835072259802054889,604462909807314587353088,302257196228416634933113,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(277,1),(1663,1),(5503,1),(8191,1),(131071,1)] [] [5,11,11,3,67,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191 : Empty ⟨8191,135650411397332759,4611686018427387904,2306056993754656903,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(277,1),(1663,1),(5503,1),(8191,1)] [8863,16381,17791,71167,104527,131071] [3,7,3,0,0,3,7,3,5,3,7,3,53,3,5,3,0,3,5,3,11,53,3,17,3,3,3,5,3,3,0,3,0,3,5,3,3,7,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_8863
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791
  · rw [take_by_shift _ 71167 9 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_71167
  · rw [take_by_shift _ 104527 4 6533 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_104527
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_131071

theorem sub_43_47_277_1663_5503_8863_17791_131071_142327_312643 : Empty ⟨312643,284461096434331135371259,9671406556917033397649408,4835838639383629301311403,false⟩ := by
  apply witness_split _ [(5503,1),(8863,1),(131071,1),(142327,1),(312643,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_5503 | exact prime_8863 | exact prime_131071 | exact prime_142327 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8863_17791_131071_142327 : Empty ⟨142327,71115501573372043742393,2417851639229258349412352,1208963526747324743620681,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(5503,1),(8863,1),(131071,1),(142327,1)] [312643] [3,281,11,5,5,3,7,3,11,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_131071 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_17791_131071_142327_312643

theorem sub_43_47_277_1663_5503_8863_17791_131071_312643 : Empty ⟨312643,35557886884872056808547,1208925819614629174706176,604484077042824965745299,false⟩ := by
  apply witness_split _ [(5503,1),(8863,1),(17791,1),(131071,1),(312643,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_5503 | exact prime_8863 | exact prime_17791 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8863_17791_131071 : Empty ⟨131071,8889500154516444737969,302231454903657293676544,151121502626779560545473,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(5503,1),(8863,1),(17791,1),(131071,1)] [142327,312643] [3,11,0,3,3,5,5,3,7,11,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_17791 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_17791_131071_142327
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_17791_131071_312643

theorem sub_43_47_277_1663_5503_8863_17791_142327_312643 : Empty ⟨312643,2170282491430836229,73786976294838206464,36894802354324215893,false⟩ := by
  apply witness_split _ [(5503,1),(8863,1),(142327,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_5503 | exact prime_8863 | exact prime_142327 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8863_17791_142327 : Empty ⟨142327,542572358289568583,18446744073709551616,9223730090922665911,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(5503,1),(8863,1),(142327,1)] [312643] [3,281,5,5,3,7,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_17791_142327_312643

theorem sub_43_47_277_1663_5503_8863_17791 : Empty ⟨17791,67822021305372239,2305843009213693952,1152974362191328063,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(5503,1),(8863,1),(17791,1)] [131071,142327] [7,3,0,3,7,3,0,3,3,7,3,5,3,7,3,5,3,5,3,7,3,17,3,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_17791_131071
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_17791_142327

theorem sub_43_47_277_1663_5503_8863_71167_131071 : Empty ⟨131071,35559499606344321435953,1208925819614629174706176,604511493307853464411201,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(5503,1),(8863,1),(71167,1),(131071,1)] [] [317,3,5,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_71167 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8863_71167 : Empty ⟨71167,271299521681716943,9223372036854775808,4612091868589188031,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(5503,1),(8863,1),(71167,1)] [131071] [0,317,3,3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_71167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_71167_131071

theorem sub_43_47_277_1663_5503_8863_104527 : Empty ⟨104527,8478148072700689,288230376151711744,144128517235911713,false⟩ := by
  apply witness_split _ [(1663,1),(5503,1),(8863,1),(104527,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_104527) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8863_131071 : Empty ⟨131071,69453123572468428901,2361183241434822606848,1180703100731963291317,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(1663,1),(5503,1),(8863,1),(131071,1)] [] [3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8863 : Empty ⟨8863,529889323896731,18014398509481984,9008118506244427,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(1663,1),(5503,1),(8863,1)] [17791,71167,104527,131071] [3,7,3,0,5,3,7,5,3,7,3,53,3,5,3,53,3,17,3,3,0,3,0,3,7,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_1663 | exact prime_5503 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_17791
  · rw [take_by_shift _ 71167 9 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_71167
  · rw [take_by_shift _ 104527 4 6533 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_104527
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863_131071

theorem sub_43_47_277_1663_5503_17791 : Empty ⟨17791,2119677299062181,72057594037927936,36034514084057077,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(17791,1)] [] [7,3,7,3,3,7,3,3,5,5,3,3,17,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503 : Empty ⟨5503,16560909705449,562949953421312,281535464992633,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(277,1),(1663,1),(5503,1)] [8191,8863,17791] [0,3,7,5,3,7,3,53,3,5,0,3,5,3,53,3,17,3,5,3,0,3,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8863
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_17791

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573_2501143_4194271 : Empty ⟨4194271,19089377230653938957143863853471,649037107316853453566312041152512,324519412921116962271445685509007,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(1048573,1),(2501143,1),(4194271,1)] [] [3,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_1048573 | exact prime_2501143 | exact prime_4194271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573_2501143 : Empty ⟨2501143,596543180685998218296291150271,20282409603651670423947251286016,10141234071661969711036949554607,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(131071,1),(1048573,1),(2501143,1)] [4194271] [3,5,3,0,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_1048573 | exact prime_2501143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 4194271 5 131071 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573_2501143_4194271

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573_4194271 : Empty ⟨4194271,2386173107864420162053240868971,81129638414606681695789005144064,40564942833695142754905094772507,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(312643,1),(1048573,1),(4194271,1)] [] [3,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_312643 | exact prime_1048573 | exact prime_4194271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573 : Empty ⟨1048573,74567927399278066453140565771,2535301200456458802993406410752,1267654765787727129703389618107,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(131071,1),(312643,1),(1048573,1)] [2501143,4194271] [3,7,3,5,3,3,0,3,0,233,3,7,3,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_312643 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 2501143 3 312643 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573_2501143
  · rw [take_by_shift _ 4194271 5 131071 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573_4194271

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_2501143 : Empty ⟨2501143,298271874797767964534569932949,10141204801825835211973625643008,5070621871562055397087688860133,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(131071,1),(524287,1),(2501143,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_524287 | exact prime_2501143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287 : Empty ⟨524287,37283999256499356388651727449,1267650600228229401496703205376,633827987360489058607079366633,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(131071,1),(312643,1),(524287,1)] [1048573,2501143] [3,7,0,3,5,3,0,13,3,3,233,3,7,3,3,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_1048573
  · rw [take_by_shift _ 2501143 3 312643 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287_2501143

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_312643 : Empty ⟨312643,71113720646324162889127,2417851639229258349412352,1208933250987510769115159,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(131071,1),(312643,1)] [524287] [0,3,7,5,3,3,13,3,19,3,233,5,3,7,3,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_312643_524287

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_770047_1048573_3405823 : Empty ⟨3405823,625522117097432977007316104627336857,21267647932558653966460912964485513216,10633875990656360609124373778664726569,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(131071,1),(770047,1),(1048573,1),(3405823,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_770047 | exact prime_1048573 | exact prime_3405823) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_770047_1048573 : Empty ⟨1048573,305430810917957580521115360955417,10384593717069655257060992658440192,5192323785605278868858961136242089,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(11953,1),(16381,1),(131071,1),(770047,1),(1048573,1)] [3405823] [3,7,5,271,3,3,233,7,3,11,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_770047 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 3405823 11 1663 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_770047_1048573_3405823

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_770047 : Empty ⟨770047,152715551100155378804026051833523,5192296858534827628530496329220096,2596164368702641439668442881169891,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(11953,1),(16381,1),(131071,1),(524287,1),(770047,1)] [1048573] [3,7,271,0,3,13,3,3,233,7,11,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_770047_1048573

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_1048573_2247163 : Empty ⟨2247163,74568132724271688485575555981,2535301200456458802993406410752,1267658256312618704254784451677,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(16381,1),(131071,1),(1048573,1),(2247163,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_131071 | exact prime_1048573 | exact prime_2247163) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_1048573 : Empty ⟨1048573,18642041476876094945493485417,633825300114114700748351602688,316914705106893614073389252089,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8863,1),(11953,1),(16381,1),(131071,1),(1048573,1)] [2247163] [3,7,5,3,233,7,11,3,3,3,3,3,0,19,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 2247163 2 561791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_1048573_2247163

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_2247163 : Empty ⟨2247163,37284101919094074271449819439,1267650600228229401496703205376,633829732624599262614646930463,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(16381,1),(131071,1),(524287,1),(2247163,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_131071 | exact prime_524287 | exact prime_2247163) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_524287 : Empty ⟨524287,9321029627681560740823903523,316912650057057350374175801344,158457503670586532594006359891,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8863,1),(11953,1),(16381,1),(131071,1),(524287,1)] [770047,1048573,2247163] [3,7,0,3,13,3,3,233,3,7,3,11,3,5,3,0,3,3,3,0,3,19,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_770047
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_1048573
  · rw [take_by_shift _ 2247163 2 561791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_524287_2247163

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071_770047 : Empty ⟨770047,291282353177086936742711629,9903520314283042199192993792,4951800004010477924626097693,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(11953,1),(16381,1),(131071,1),(770047,1)] [] [3,271,13,3,7,11,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_131071 : Empty ⟨131071,17778487026536154321629,604462909807314587353088,302234279451114623467693,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8863,1),(11953,1),(16381,1),(131071,1)] [312643,524287,770047] [3,0,3,11,3,13,3,19,3,3,5,3,7,3,5,3,11,7,3,5,3,11,3,0,3,3,3,3,19,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071_770047

theorem sub_43_47_277_1663_8191_8863_11953_16381_312643_524287_1048573 : Empty ⟨1048573,568912477964447257235701,19342813113834066795298816,9671512125395603373006917,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(312643,1),(1048573,1)] [] [3,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_312643 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_312643_524287 : Empty ⟨524287,284456510261609024030119,9671406556917033397649408,4835760674447353408512023,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(312643,1),(524287,1)] [1048573] [3,0,5,3,3,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_312643_524287_1048573

theorem sub_43_47_277_1663_8191_8863_11953_16381_312643 : Empty ⟨312643,542558770790824537,18446744073709551616,9223499103444017129,false⟩ := by
  apply witness_split _ [(8863,1),(11953,1),(16381,1),(312643,1)] [524287] [0,5,19,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_312643_524287

theorem sub_43_47_277_1663_8191_8863_11953_16381_524287_770047_1048573 : Empty ⟨1048573,2330269937041432357433111527,79228162514264337593543950336,39614588929704350076362895959,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(11953,1),(16381,1),(770047,1),(1048573,1)] [] [3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_770047 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_524287_770047 : Empty ⟨770047,1165136079683189865065697613,39614081257132168796771975168,19807313354614227706116859421,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(11953,1),(16381,1),(524287,1),(770047,1)] [1048573] [3,0,3,11,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_524287_770047_1048573

theorem sub_43_47_277_1663_8191_8863_11953_16381_524287_1048573 : Empty ⟨1048573,142228574412921965541527,4835703278458516698824704,2417885765019673414205959,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8863,1),(11953,1),(16381,1),(1048573,1)] [] [3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381_524287 : Empty ⟨524287,71114355026524255867613,2417851639229258349412352,1208944035450912349749421,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8863,1),(11953,1),(16381,1),(524287,1)] [770047,1048573] [3,0,3,3,3,5,0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_524287_770047
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_524287_1048573

theorem sub_43_47_277_1663_8191_8863_11953_16381_770047 : Empty ⟨770047,2222324947372698283699,75557863725914323419136,37779524105335870822883,false⟩ := by
  apply witness_split _ [(1663,1),(8863,1),(11953,1),(16381,1),(770047,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953_16381 : Empty ⟨16381,135640126546193699,4611686018427387904,2305882151285292883,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8863,1),(11953,1),(16381,1)] [131071,312643,524287,770047] [3,7,3,0,3,0,181,3,7,3,19,5,3,11,3,5,3,5,3,7,3,5,3,3,5,3,7,3,3,17,3,11,3,0,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_11953 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_131071
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381_770047

theorem sub_43_47_277_1663_8191_8863_11953_131071 : Empty ⟨131071,8889786168998085589919,302231454903657293676544,151126364872967455028623,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8191,1),(8863,1),(11953,1),(131071,1)] [] [3,3,7,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863 | exact prime_11953 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_11953 : Empty ⟨11953,67824203439342689,2305843009213693952,1153011458468825713,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8191,1),(8863,1),(11953,1)] [16381,131071] [3,7,3,0,5,3,11,5,3,7,3,0,3,7,3,53,3,5,3,53,3,17,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8191 | exact prime_8863 | exact prime_11953) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_16381
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_11953_131071

theorem sub_43_47_277_1663_8191_8863_16381_17791_131071_142327_312643_524287 : Empty ⟨524287,19089797521436518661364367083013,649037107316853453566312041152512,324526557864420817243194240411221,false⟩ := by
  apply witness_split _ [(43,1),(8863,1),(16381,1),(131071,1),(142327,1),(312643,1),(524287,1)] [] [5,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_8863 | exact prime_16381 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_16381_17791_131071_142327_312643 : Empty ⟨312643,36410968651590672020027899,1237940039285380274899124224,618986467077041424340474283,false⟩ := by
  apply witness_split _ [(43,1),(8863,1),(16381,1),(131071,1),(142327,1),(312643,1)] [524287] [0,3,3,19,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_8863 | exact prime_16381 | exact prime_131071 | exact prime_142327 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_131071_142327_312643_524287

theorem sub_43_47_277_1663_8191_8863_16381_17791_131071_142327_524287 : Empty ⟨524287,4772464645211950163895882190151,162259276829213363391578010288128,81131898968603152786229997232567,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(16381,1),(131071,1),(142327,1),(524287,1)] [] [3,3,3,3,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_131071 | exact prime_142327 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_16381_17791_131071_142327 : Empty ⟨142327,9102771278349358583935673,309485009821345068724781056,154747111731939095926906441,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(16381,1),(131071,1),(142327,1)] [312643,524287] [3,0,281,3,11,3,3,19,5,3,7,3,11,3,3,0,3,5,7,3,19,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_131071 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_131071_142327_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_131071_142327_524287

theorem sub_43_47_277_1663_8191_8863_16381_17791_131071_312643 : Empty ⟨312643,4551403059717760129197667,154742504910672534362390528,77373852015201922196360339,false⟩ := by
  apply witness_split _ [(43,1),(8863,1),(16381,1),(17791,1),(131071,1),(312643,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_8863 | exact prime_16381 | exact prime_17791 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_8191_8863_16381_17791_131071 : Empty ⟨131071,1137854404386472268556209,38685626227668133590597632,19343524874570028565455553,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(8863,1),(16381,1),(17791,1),(131071,1)] [142327,312643] [3,11,0,3,3,3,5,7,3,11,3,3,0,3,5,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_8863 | exact prime_16381 | exact prime_17791 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_131071_142327
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_8191_8863_16381_17791_131071_312643

theorem sub_43_47_277_1663_8191_8863_16381_17791_142327_312643 : Empty ⟨312643,277795764521447704069,9444732965739290427392,4722527996864610969173,false⟩ := by
  apply witness_split _ [(43,1),(8863,1),(16381,1),(142327,1),(312643,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_8863 | exact prime_16381 | exact prime_142327 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h
end Core3139HeightTwoLeaves
