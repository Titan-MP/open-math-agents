import LeafH2W47Batch00
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_277_1663_4447_8191_95287 : Empty ⟨95287,271286271308132039,9223372036854775808,4611866612238244663,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(8191,1),(95287,1)] [131071,190573,262111,312643] [0,3,0,3,0,7,3,3,7,3,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_8191 | exact prime_95287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071
  · rw [take_by_shift _ 190573 1 95287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_190573
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_312643

theorem sub_43_47_277_1663_4447_8191_131071_262111_312643 : Empty ⟨312643,568926186211852972344811,19342813113834066795298816,9671745165601500529861787,false⟩ := by
  apply witness_split _ [(43,1),(277,1),(4447,1),(131071,1),(262111,1),(312643,1)] [] [5,281,563] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_277 | exact prime_4447 | exact prime_131071 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_131071_262111 : Empty ⟨262111,142232001485734976223497,4835703278458516698824704,2417944025257494595799449,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(4447,1),(131071,1),(262111,1)] [312643] [3,11,3,3,3,3,3,0,3,5,281,3,563] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_131071_262111_312643

theorem sub_43_47_277_1663_4447_8191_131071_312643 : Empty ⟨312643,17779011148945628746891,604462909807314587353088,302243189532075688697147,false⟩ := by
  apply witness_split _ [(43,1),(277,1),(4447,1),(8191,1),(131071,1),(312643,1)] [] [5,281,563] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_277 | exact prime_4447 | exact prime_8191 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_131071 : Empty ⟨131071,4444767003939762887657,151115727451828646838272,75561039066975969090169,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(4447,1),(8191,1),(131071,1)] [262111,312643] [3,11,0,7,3,7,3,11,3,11,3,3,3,0,67,3,3,5,281,7,3,3,563,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_4447 | exact prime_8191 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_131071_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_131071_312643

theorem sub_43_47_277_1663_4447_8191_262111_312643 : Empty ⟨312643,4340595449884817941,147573952589676412928,73790122648041904997,false⟩ := by
  apply witness_split _ [(43,1),(277,1),(4447,1),(262111,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_277 | exact prime_4447 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_262111 : Empty ⟨262111,1085152333359286007,36893488147419103232,18447589667107862119,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(4447,1),(262111,1)] [312643] [3,3,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_4447 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_262111_312643

theorem sub_43_47_277_1663_4447_8191_312643 : Empty ⟨312643,135644125313346421,4611686018427387904,2305950130326889157,false⟩ := by
  apply witness_split _ [(43,1),(277,1),(4447,1),(8191,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_277 | exact prime_4447 | exact prime_8191 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191 : Empty ⟨8191,33911139794002967,1152921504606846976,576489376498050439,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(4447,1),(8191,1)] [8863,8893,16381,95287,131071,262111,312643] [3,7,3,0,3,0,3,7,3,0,0,3,5,3,7,3,53,3,5,3,7,0,3,5,3,11,3,53,3,17,3,11,3,0,3,5,3,67,3,5,3,83,3,7,3,7,3,0,3,3,5,3,211,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_4447 | exact prime_8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_8893
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_16381
  · rw [take_by_shift _ 95287 3 11911 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_131071
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_312643

theorem sub_43_47_277_1663_4447_8863_8893 : Empty ⟨8893,264903443862257,9007199254740992,4503358545658369,false⟩ := by
  exact @above ⟨8893,264903443862257,9007199254740992,4503358545658369,false⟩ (by decide)

theorem sub_43_47_277_1663_4447_8863_131071 : Empty ⟨131071,17362531807569952613,590295810358705651712,295163040728689194421,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(4447,1),(8863,1),(131071,1)] [] [3,11,3,5,7,3,7,11,3,3,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_8863 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8863 : Empty ⟨8863,132466615861403,4503599627370496,2251932469643851,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(1663,1),(4447,1),(8863,1)] [8893,131071] [3,7,3,0,5,3,7,3,0,3,5,3,7,53,3,5,3,7,53,3,17,3,11,3,3,5,3,83,3,7,3,5,3,211] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8863_8893
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8863_131071

theorem sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_312643_524287 : Empty ⟨524287,291284890159897042548350929,9903520314283042199192993792,4951843132718249723321965793,false⟩ := by
  apply witness_split _ [(71143,1),(131071,1),(190573,1),(312643,1),(524287,1)] [] [5,3,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_71143 | exact prime_131071 | exact prime_190573 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_312643 : Empty ⟨312643,555582896695697285167,18889465931478580854784,9444909243826853847839,false⟩ := by
  apply witness_split _ [(71143,1),(131071,1),(190573,1),(312643,1)] [524287] [0,5,5,3,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_71143 | exact prime_131071 | exact prime_190573 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_312643_524287

theorem sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_524287_770047 : Empty ⟨770047,1193105176885295847552420715483,40564819207303340847894502572032,20282788007050029408391152163211,false⟩ := by
  apply witness_split _ [(1663,1),(71143,1),(131071,1),(190573,1),(524287,1),(770047,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_71143 | exact prime_131071 | exact prime_190573 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_524287 : Empty ⟨524287,72821455461301589169185483,2475880078570760549798248448,1237964742842127015876153211,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(71143,1),(131071,1),(190573,1),(524287,1)] [770047] [3,17,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_71143 | exact prime_131071 | exact prime_190573 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_524287_770047

theorem sub_43_47_277_1663_4447_8893_71143_95287_131071_190573 : Empty ⟨190573,138896168436946918709,4722366482869645213696,2361234863428097618053,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(71143,1),(131071,1),(190573,1)] [312643,524287] [3,0,5,11,3,3,17,7,3,11,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_71143 | exact prime_131071 | exact prime_190573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_131071_190573_524287

theorem sub_43_47_277_1663_4447_8893_71143_95287_131071_312643 : Empty ⟨312643,277792906012094615773,9444732965739290427392,4722479402205608468141,false⟩ := by
  apply witness_split _ [(71143,1),(95287,1),(131071,1),(312643,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_71143 | exact prime_95287 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_71143_95287_131071 : Empty ⟨131071,69448448635700550671,2361183241434822606848,1180623626806909361407,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(71143,1),(95287,1),(131071,1)] [190573,312643] [3,11,0,3,5,3,7,3,11,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_71143 | exact prime_95287 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 190573 1 95287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_131071_190573
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_131071_312643

theorem sub_43_47_277_1663_4447_8893_71143_95287_190573_312643 : Empty ⟨312643,4238793453133777,144115188075855872,72059488703274209,false⟩ := by
  apply witness_split _ [(71143,1),(190573,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact prime_71143 | exact prime_190573 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_71143_95287_190573 : Empty ⟨190573,1059701752767179,36028797018963968,18014929797042043,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(71143,1),(190573,1)] [312643] [3,5,3,7,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_71143 | exact prime_190573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_190573_312643

theorem sub_43_47_277_1663_4447_8893_71143_95287_312643 : Empty ⟨312643,2119407847747363,72057594037927936,36029933411705171,false⟩ := by
  apply witness_split _ [(71143,1),(95287,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact prime_71143 | exact prime_95287 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_71143_95287 : Empty ⟨95287,529853656687601,18014398509481984,9007512163689217,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(71143,1),(95287,1)] [131071,190573,312643] [0,3,0,5,3,3,7,3,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_71143 | exact prime_95287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_131071
  · rw [take_by_shift _ 190573 1 95287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_190573
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287_312643

theorem sub_43_47_277_1663_4447_8893_71143_131071_312643 : Empty ⟨312643,34724477667573320269,1180591620717411303424,590316120348746444573,false⟩ := by
  apply witness_split _ [(43,1),(277,1),(71143,1),(131071,1),(312643,1)] [] [5,563] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_277 | exact prime_71143 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_71143_131071 : Empty ⟨131071,8681147183769341663,295147905179352825856,147579502124078808271,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(71143,1),(131071,1)] [312643] [3,11,5,3,7,11,3,11,3,3,0,67,3,3,5,7,3,3,563,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_71143 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_131071_312643

theorem sub_43_47_277_1663_4447_8893_71143 : Empty ⟨71143,66232402161953,2251799813685248,1125950836753201,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(71143,1)] [95287,131071] [0,3,5,3,3,7,11,3,3,11,3,3,67,83,3,7,3,0,3,211,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_71143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 95287 3 11911 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_95287
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143_131071

theorem sub_43_47_277_1663_4447_8893_95287_131071_190573_312643 : Empty ⟨312643,69448838259770264917,2361183241434822606848,1180630250416094503589,false⟩ := by
  apply witness_split _ [(8893,1),(131071,1),(190573,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_8893 | exact prime_131071 | exact prime_190573 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_95287_131071_190573 : Empty ⟨190573,17362265098600971959,590295810358705651712,295158506676216523303,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8893,1),(131071,1),(190573,1)] [312643] [3,5,11,5,7,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8893 | exact prime_131071 | exact prime_190573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_95287_131071_190573_312643

theorem sub_43_47_277_1663_4447_8893_95287_131071_312643 : Empty ⟨312643,34724601340477031023,1180591620717411303424,590318222788109527391,false⟩ := by
  apply witness_split _ [(8893,1),(95287,1),(131071,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_8893 | exact prime_95287 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_95287_131071 : Empty ⟨131071,8681178102094162421,295147905179352825856,147580027735600761157,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8893,1),(95287,1),(131071,1)] [190573,312643] [3,11,0,3,5,7,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8893 | exact prime_95287 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 190573 1 95287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_95287_131071_190573
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_95287_131071_312643

theorem sub_43_47_277_1663_4447_8893_95287_190573 : Empty ⟨190573,132464581017929,4503599627370496,2251897877304793,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8893,1),(190573,1)] [] [3,7,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8893 | exact prime_190573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893_95287 : Empty ⟨95287,66232638051851,2251799813685248,1125954846881467,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(8893,1),(95287,1)] [131071,190573] [0,0,3,3,7,3,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_8893 | exact prime_95287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_95287_131071
  · rw [take_by_shift _ 190573 1 95287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_95287_190573

theorem sub_43_47_277_1663_4447_8893_131071 : Empty ⟨131071,1085158650960189413,36893488147419103232,18447697066323220021,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(8893,1),(131071,1)] [] [3,11,3,5,7,11,3,11,3,67,3,7,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_8893 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8893 : Empty ⟨8893,8279166642203,281474976710656,140745832917451,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(8893,1)] [71143,95287,131071] [3,7,3,0,5,3,0,3,53,3,5,3,7,3,5,3,11,53,3,17,3,11,3,3,5,3,67,3,5,3,83,3,7,7,3,0,3,3,5,3,211] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 71143 3 8893 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_71143
  · rw [take_by_shift _ 95287 3 11911 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_95287
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893_131071

theorem sub_43_47_277_1663_4447 : Empty ⟨4447,4140048808937,140737488355328,70380829751929,false⟩ := by
  apply witness_split _ [(43,1),(47,1),(277,1),(1663,1),(4447,1)] [5503,8191,8863,8893] [0,3,7,3,0,3,5,3,3,53,3,5,0,3,5,3,3,53,3,17,3,5,0,3,5,3,7,3,59,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_43 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 5503 7 43 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_5503
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8893

theorem sub_43_47_277_1663_5503_8191_8863 : Empty ⟨8863,4340323452038123621,147573952589676412928,73785498684648101557,false⟩ := by
  exact @above ⟨8863,4340323452038123621,147573952589676412928,73785498684648101557,false⟩ (by decide)

theorem sub_43_47_277_1663_5503_8191_16381_17791 : Empty ⟨17791,34722433835937586961,1180591620717411303424,590281375210938978337,false⟩ := by
  exact @above ⟨17791,34722433835937586961,1180591620717411303424,590281375210938978337,false⟩ (by decide)

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343_2501143_4194271 : Empty ⟨4194271,625520892453177368271680720325175237,21267647932558653966460912964485513216,10633855171704015260618572245527979029,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(1048573,1),(2277343,1),(2501143,1),(4194271,1)] [] [3,5,5,3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_1048573 | exact prime_2277343 | exact prime_2501143 | exact prime_4194271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343_2501143 : Empty ⟨2501143,19547532549692285223519763909804837,664613997892457936451903530140172288,332308053344768848799835986466682229,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(131071,1),(1048573,1),(2277343,1),(2501143,1)] [4194271] [3,5,5,3,0,3,5,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_1048573 | exact prime_2277343 | exact prime_2501143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 4194271 5 131071 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343_2501143_4194271

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343_4194271 : Empty ⟨4194271,78190142818398920792838744303953737,2658455991569831745807614120560689152,1329232427912781653478258653167213529,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(312643,1),(1048573,1),(2277343,1),(4194271,1)] [] [3,5,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_312643 | exact prime_1048573 | exact prime_2277343 | exact prime_4194271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343 : Empty ⟨2277343,2443442545641510752938512331383337,83076749736557242056487941267521536,41538523275905682799954709633516729,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(131071,1),(312643,1),(1048573,1),(2277343,1)] [2501143,4194271] [3,5,3,0,3,0,3,5,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_312643 | exact prime_1048573 | exact prime_2277343) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 2501143 3 312643 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343_2501143
  · rw [take_by_shift _ 4194271 5 131071 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343_4194271

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2501143_4194271 : Empty ⟨4194271,19547536472641702970431200668226853,664613997892457936451903530140172288,332308120034908950497330411359856501,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(1048573,1),(2501143,1),(4194271,1)] [] [3,5,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_1048573 | exact prime_2501143 | exact prime_4194271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2501143 : Empty ⟨2501143,610860660411695059770193176069253,20769187434139310514121985316880384,10384631226998816016093283993177301,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(131071,1),(1048573,1),(2501143,1)] [4194271] [3,3,0,3,3,5,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_1048573 | exact prime_2501143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 4194271 5 131071 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2501143_4194271

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_4194271 : Empty ⟨4194271,2443443036010384029135687911693353,83076749736557242056487941267521536,41538531612176528495306694498787001,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(312643,1),(1048573,1),(4194271,1)] [] [3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_312643 | exact prime_1048573 | exact prime_4194271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573 : Empty ⟨1048573,76357613080537009907763172735753,2596148429267413814265248164610048,1298079422369129168431973936507801,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(131071,1),(312643,1),(1048573,1)] [2277343,2501143,4194271] [3,7,3,5,3,3,0,3,0,3,0,233,3,3,5,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_312643 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 2277343 5 71167 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2277343
  · rw [take_by_shift _ 2501143 3 312643 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_2501143
  · rw [take_by_shift _ 4194271 5 131071 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573_4194271

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2277343_2501143_4194271 : Empty ⟨4194271,312760744499046802539312637095486103,10633823966279326983230456482242756608,5316932656483795643168314830623263751,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(524287,1),(2277343,1),(2501143,1),(4194271,1)] [] [3,5,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_524287 | exact prime_2277343 | exact prime_2501143 | exact prime_4194271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2277343_2501143 : Empty ⟨2501143,9773775595862681132342246520728503,332306998946228968225951765070086144,166154185129665579249818190852384551,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(131071,1),(524287,1),(2277343,1),(2501143,1)] [4194271] [3,5,0,3,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_524287 | exact prime_2277343 | exact prime_2501143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 4194271 5 131071 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2277343_2501143_4194271

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2277343 : Empty ⟨2277343,1221722437948288529387914637020003,41538374868278621028243970633760768,20769281445120904999594548829340051,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(131071,1),(312643,1),(524287,1),(2277343,1)] [2501143] [0,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_312643 | exact prime_524287 | exact prime_2277343) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 2501143 3 312643 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2277343_2501143

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2501143 : Empty ⟨2501143,305430621487742262867473480341207,10384593717069655257060992658440192,5192320565291618468747049165800519,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(131071,1),(524287,1),(2501143,1)] [] [5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_524287 | exact prime_2501143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287 : Empty ⟨524287,38178842950519904015754201704707,1298074214633706907132624082305024,649040330158838368267821428980019,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(131071,1),(312643,1),(524287,1)] [1048573,2277343,2501143] [3,7,0,3,5,3,0,13,3,5,3,0,3,233,43,3,5,5,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_1048573
  · rw [take_by_shift _ 2277343 5 71167 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2277343
  · rw [take_by_shift _ 2501143 3 312643 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287_2501143
end Core3139HeightTwoLeaves
