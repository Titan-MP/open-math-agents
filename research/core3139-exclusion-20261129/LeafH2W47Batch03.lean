import LeafH2W47Batch02
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_770047 : Empty ⟨770047,9544823893273295060432784980317,324518553658426726783156020576256,162262006185646016027357344665389,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(262111,1),(770047,1)] [] [3,3,13,5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111 : Empty ⟨262111,582570574242669431658510317,19807040628566084398385987584,9903699762125380338194675389,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(262111,1)] [312643,524221,524287,770047] [3,0,0,281,3,11,3,3,43,3,5,3,5,29,3,0,3,0,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_770047

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287_1048447_1048573 : Empty ⟨1048573,9773881100639923323431742959553691,332306998946228968225951765070086144,166155978710878696498339630312412747,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(312643,1),(1048447,1),(1048573,1)] [] [3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_1048447 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287_1048447 : Empty ⟨1048447,4886945210882984283852491167553929,166153499473114484112975882535043072,83078068585010732825492349848416793,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(312643,1),(524287,1),(1048447,1)] [1048573] [3,0,13] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_524287 | exact prime_1048447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287_1048447_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287_1048573 : Empty ⟨1048573,76358518928798128987187150692123,2596148429267413814265248164610048,1298094821789568192782181561766091,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(131071,1),(142327,1),(312643,1),(1048573,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287 : Empty ⟨524287,38179295875082406901861281641737,1298074214633706907132624082305024,649048029876400917331641787909529,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(131071,1),(142327,1),(312643,1),(524287,1)] [1048447,1048573] [3,0,5,3,13,0,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 1048447 7 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287_1048447
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_312643 : Empty ⟨312643,72821366684816535412591351,2475880078570760549798248448,1237963233641881102014052967,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(131071,1),(142327,1),(312643,1)] [524287] [0,5,3,3,3,3,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_312643_524287

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047_1048447_1048573 : Empty ⟨1048573,40033893048944436088236307627548221257,1361129467683753853853498429727072845824,680576181832055413500017229668319761369,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(770047,1),(1048447,1),(1048573,1)] [] [3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_770047 | exact prime_1048447 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047_1048447 : Empty ⟨1048447,20016965614174627387309370942341996483,680564733841876926926749214863536422912,340288415440968665584259306019813940211,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(524287,1),(770047,1),(1048447,1)] [1048573] [3,0,13] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_524287 | exact prime_770047 | exact prime_1048447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047_1048447_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047_1048573 : Empty ⟨1048573,312765087757324763196178343566482121,10633823966279326983230456482242756608,5317006491874520974335031840630196057,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(8191,1),(131071,1),(142327,1),(770047,1),(1048573,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327 | exact prime_770047 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047 : Empty ⟨770047,156382693017104701457919243785068099,5316911983139663491615228241121378304,2658505781290779924784627144346157683,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(8191,1),(131071,1),(142327,1),(524287,1),(770047,1)] [1048447,1048573] [3,0,13,0,5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 1048447 7 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047_1048447
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_524287 : Empty ⟨524287,9544854498237017959322228978099,324518553658426726783156020576256,162262526470029305308477892627683,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(131071,1),(142327,1),(524287,1)] [770047] [3,43,5,5,29,0,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_524287_770047

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_770047 : Empty ⟨770047,298276884639719660144003654077,10141204801825835211973625643008,5070707038875234222448062119309,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(8191,1),(131071,1),(142327,1),(770047,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327 : Empty ⟨142327,18205399901651229115584077,618970019642690137449562112,309491798328070894964929309,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(131071,1),(142327,1)] [262111,312643,524287,770047] [3,0,281,3,11,3,0,3,5,3,43,7,3,3,5,11,3,0,3,3,3,0,3,67,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_131071 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_770047

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_312643_524221_524287 : Empty ⟨524287,305434765069933096327011117677251,10384593717069655257060992658440192,5192391006188862637559189000513267,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(17791,1),(131071,1),(312643,1),(524221,1),(524287,1)] [] [5,47,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_312643 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_312643_524221 : Empty ⟨524221,582571692736865679154758973,19807040628566084398385987584,9903718776526716545630902541,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(17791,1),(131071,1),(312643,1),(524221,1)] [524287] [0,5,3,47,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_312643 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_312643_524221_524287

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_312643_524287 : Empty ⟨524287,152717673857486124766785785127841,5192296858534827628530496329220096,2596200455577264121035358347173297,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(17791,1),(131071,1),(262111,1),(312643,1),(524287,1)] [] [5,47,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_262111 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_312643 : Empty ⟨312643,291286402023102088678120543,9903520314283042199192993792,4951868834392735507528049231,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(17791,1),(131071,1),(262111,1),(312643,1)] [524221,524287] [0,5,0,3,47,3,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_312643_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_312643_524287

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_524221_524287_770047 : Empty ⟨770047,1251063174631681055448044644571813377,42535295865117307932921825928971026432,21268073968738577942616758957720827409,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(17791,1),(131071,1),(524221,1),(524287,1),(770047,1)] [] [5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_524221 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_524221_524287 : Empty ⟨524287,76358935503532913713134520743377,2596148429267413814265248164610048,1298101903560059533123286852637409,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(17791,1),(131071,1),(524221,1),(524287,1)] [770047] [47,43,5,5,29,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_524221_524287_770047

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_524221_770047 : Empty ⟨770047,2386218187045799448485361347071,81129638414606681695789005144064,40565709179778590624251142900207,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(17791,1),(131071,1),(524221,1),(770047,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_524221 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_524221 : Empty ⟨524221,145643389028400310732737071,4951760157141521099596496896,2475937613482805282456530207,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(17791,1),(131071,1),(524221,1)] [524287,770047] [0,3,47,43,5,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_524221_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_524221_770047

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_524287_770047 : Empty ⟨770047,625532780575147796682205462645263307,21267647932558653966460912964485513216,10634057269777512543597492864969476219,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(17791,1),(131071,1),(262111,1),(524287,1),(770047,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_262111 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111_524287 : Empty ⟨524287,38179540582629302424480137893307,1298074214633706907132624082305024,649052189904698141216162344186219,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(17791,1),(131071,1),(262111,1),(524287,1)] [770047] [47,43,5,5,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_262111 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_524287_770047

theorem sub_43_47_277_1663_5503_8191_17791_131071_262111 : Empty ⟨262111,72821833428311788055931461,2475880078570760549798248448,1237971168281300396950834837,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(17791,1),(131071,1),(262111,1)] [312643,524221,524287] [3,0,0,11,3,3,47,3,43,3,3,5,3,3,0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_131071 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_312643
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111_524287

theorem sub_43_47_277_1663_5503_8191_17791_131071_312643_524287 : Empty ⟨524287,4772445515703914936667069928321,162259276829213363391578010288128,81131573766966553923340188781457,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(17791,1),(131071,1),(312643,1),(524287,1)] [] [5,47,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_17791 | exact prime_131071 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_312643 : Empty ⟨312643,9102734791638768339987583,309485009821345068724781056,154746491457859061779788911,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(17791,1),(131071,1),(312643,1)] [524287] [0,3,47,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_17791 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_312643_524287

theorem sub_43_47_277_1663_5503_8191_17791_131071_524287 : Empty ⟨524287,1193115195136093548759559154267,40564819207303340847894502572032,20282958317313590328912505622539,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(17791,1),(131071,1),(524287,1)] [] [47,43,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_17791 | exact prime_131071 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071 : Empty ⟨131071,2275690976766720419845541,77371252455336267181195264,38686746605034247137374197,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(17791,1),(131071,1)] [142327,262111,312643,524287] [3,0,11,3,0,3,47,0,3,5,3,7,3,11,3,5,11,3,3,3,0,67,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_17791 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_524287

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_312643_524221_524287 : Empty ⟨524287,18642269858493355837384801957,633825300114114700748351602688,316918587594387049235541633269,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(142327,1),(312643,1),(524221,1),(524287,1)] [] [5,3,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_142327 | exact prime_312643 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_312643_524221 : Empty ⟨524221,35557375747430998360411,1208925819614629174706176,604475387706326972126987,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(142327,1),(312643,1),(524221,1)] [524287] [0,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_142327 | exact prime_312643 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_312643_524221_524287

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_312643_524287 : Empty ⟨524287,9321152710172907975630064087,316912650057057350374175801344,158459596072939435585711089479,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(142327,1),(262111,1),(312643,1),(524287,1)] [] [5,3,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_142327 | exact prime_262111 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_312643 : Empty ⟨312643,17778721788205520975401,604462909807314587353088,302238270399493856581817,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(142327,1),(262111,1),(312643,1)] [524221,524287] [0,0,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_142327 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_312643_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_312643_524287

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_524221_524287_770047 : Empty ⟨770047,76358882415258735306772320466039,2596148429267413814265248164610048,1298101001059398500215129447922663,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(142327,1),(524221,1),(524287,1),(770047,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_142327 | exact prime_524221 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_524221_524287 : Empty ⟨524287,4660582371617785095478976039,158456325028528675187087900672,79229900317502346623142592663,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(142327,1),(524221,1),(524287,1)] [770047] [3,43,5,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_142327 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_524221_524287_770047

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_524221 : Empty ⟨524221,8889372369747457204697,302231454903657293676544,151119330285706772479849,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(142327,1),(524221,1)] [524287] [0,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_142327 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_524221_524287

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111_524287 : Empty ⟨524287,2330295631054668296693741549,79228162514264337593543950336,39615025727929361043793606333,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(142327,1),(262111,1),(524287,1)] [] [3,43,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_142327 | exact prime_262111 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_142327_262111 : Empty ⟨262111,4444694663523353233427,151115727451828646838272,75559809279897004968259,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(142327,1),(262111,1)] [312643,524221,524287] [3,0,0,281,3,3,3,3,5,3,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_142327 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_312643
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111_524287

theorem sub_43_47_277_1663_5503_8191_17791_142327_312643_524287 : Empty ⟨524287,291287133500792752797043447,9903520314283042199192993792,4951881269513476797549738599,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(142327,1),(312643,1),(524287,1)] [] [5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_142327 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_142327_312643 : Empty ⟨312643,555587175537048892681,18889465931478580854784,9444981984129831175577,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(142327,1),(312643,1)] [524287] [0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_142327 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_312643_524287

theorem sub_43_47_277_1663_5503_8191_17791_142327_524287 : Empty ⟨524287,72822016298319368581320269,2475880078570760549798248448,1237974277071429265882444573,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(142327,1),(524287,1)] [] [3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_142327 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_142327 : Empty ⟨142327,138897238150706327987,4722366482869645213696,2361253048562007575779,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(142327,1)] [262111,312643,524287] [3,0,281,0,3,5,3,7,3,3,11,3,3,3,0,67,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327_524287

theorem sub_43_47_277_1663_5503_8191_17791_262111_312643 : Empty ⟨312643,2222355837852019811233,75557863725914323419136,37780049243484336790961,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(17791,1),(262111,1),(312643,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_17791 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_262111 : Empty ⟨262111,555590736534487324091,18889465931478580854784,9445042521086284509547,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(17791,1),(262111,1)] [312643] [3,3,3,3,3,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_17791 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_262111_312643

theorem sub_43_47_277_1663_5503_8191_17791_312643 : Empty ⟨312643,69448884891690521473,2361183241434822606848,1180631043158738865041,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(8191,1),(17791,1),(312643,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_8191 | exact prime_17791 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791 : Empty ⟨17791,17362276756618324571,590295810358705651712,295158704862511517707,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(17791,1)] [131071,142327,262111,312643] [7,3,0,3,7,3,0,3,3,7,3,0,3,7,3,5,3,3,5,3,7,3,5,3,11,3,3,17,3,11,3,3,0,3,5,3,67,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_142327
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_312643

theorem sub_43_47_277_1663_5503_8191_71167_131071 : Empty ⟨131071,9103147644514484408922917,309485009821345068724781056,154753509956746234951689589,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(71167,1),(131071,1)] [] [317,5,7,11,11,3,67] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_71167 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_71167 : Empty ⟨71167,69452034733194104027,2361183241434822606848,1180684590464299768459,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(8191,1),(71167,1)] [131071] [0,317,3,3,5,3,11,3,11,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_71167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_71167_131071

theorem sub_43_47_277_1663_5503_8191_104527_131071 : Empty ⟨131071,284474639613975253236091,9671406556917033397649408,4836068873437579305013547,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(8191,1),(104527,1),(131071,1)] [] [13,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_104527 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_104527 : Empty ⟨104527,2170385818479871621,73786976294838206464,36896558914157817557,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(8191,1),(104527,1)] [131071] [0,3,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_8191 | exact prime_104527) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_104527_131071
end Core3139HeightTwoLeaves
