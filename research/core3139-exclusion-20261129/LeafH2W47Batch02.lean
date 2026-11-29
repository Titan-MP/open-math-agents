import LeafH2W47Batch01
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_2277343 : Empty ⟨2277343,2330255066305837316942656669,79228162514264337593543950336,39614336127199234388025163373,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(131071,1),(312643,1),(2277343,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_312643 | exact prime_2277343) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_312643 : Empty ⟨312643,72820502798123745230673661,2475880078570760549798248448,1237948547568103668921452237,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(131071,1),(312643,1)] [524287,2277343] [0,3,7,5,3,3,13,3,5,3,0,19,3,233,3,43,3,5,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_524287
  · rw [take_by_shift _ 2277343 5 71167 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643_2277343

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_1048573_2277343_3405823 : Empty ⟨3405823,20497114610301162336926485384040171922979,696898287454081973172991196020261297061888,348450948375119759727750251528682922690643,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(131071,1),(770047,1),(1048573,1),(2277343,1),(3405823,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_770047 | exact prime_1048573 | exact prime_2277343 | exact prime_3405823) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_1048573_2277343 : Empty ⟨2277343,10008359681912663390407764934836251299,340282366920938463463374607431768211456,170142114592515277636932003892216272083,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(131071,1),(770047,1),(1048573,1),(2277343,1)] [3405823] [3,5,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_770047 | exact prime_1048573 | exact prime_2277343) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 3405823 11 1663 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_1048573_2277343_3405823

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_1048573 : Empty ⟨1048573,312761377395797873006020352277848131,10633823966279326983230456482242756608,5316943415728563841102345988723418227,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(131071,1),(770047,1),(1048573,1)] [2277343] [3,7,5,271,3,3,3,0,233,3,5,3,3,7,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_770047 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 2277343 5 71167 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_1048573_2277343

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_2277343 : Empty ⟨2277343,5004184613327774557390583063258822881,170141183460469231731687303715884105728,85071138426572167475639912075399988977,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(131071,1),(524287,1),(770047,1),(2277343,1)] [] [3,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_524287 | exact prime_770047 | exact prime_2277343) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047 : Empty ⟨770047,156380837834572013054606014492740289,5316911983139663491615228241121378304,2658474243187724221928302246376584913,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(131071,1),(524287,1),(770047,1)] [1048573,2277343] [3,7,271,0,3,13,3,3,0,3,233,3,5,5,3,3,7,29,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_1048573
  · rw [take_by_shift _ 2277343 5 71167 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047_2277343

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_1048573_2277343 : Empty ⟨2277343,610862590270327888231711768161299,20769187434139310514121985316880384,10384664034595574099939100058742083,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(131071,1),(1048573,1),(2277343,1)] [] [5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_1048573 | exact prime_2277343) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_1048573 : Empty ⟨1048573,19089464328284507349918844638131,649037107316853453566312041152512,324520893580836624948620358848227,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(131071,1),(1048573,1)] [2277343] [3,7,5,3,3,0,233,3,3,3,7,3,3,3,3,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 2277343 5 71167 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_1048573_2277343

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_2277343 : Empty ⟨2277343,305431586417978908037246303112881,10384593717069655257060992658440192,5192336969105641436633187152918977,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(131071,1),(524287,1),(2277343,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_524287 | exact prime_2277343) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_524287 : Empty ⟨524287,9544741266734218318578583750289,324518553658426726783156020576256,162260601534481711415835923754913,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(131071,1),(524287,1)] [770047,1048573,2277343] [3,7,0,3,13,3,5,3,0,3,233,43,3,5,3,5,3,7,29,3,0,3,3,23,3,3,5,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_770047
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_1048573
  · rw [take_by_shift _ 2277343 5 71167 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287_2277343

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071_770047 : Empty ⟨770047,298273346153103191676707632447,10141204801825835211973625643008,5070646884602754258504029751599,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(131071,1),(770047,1)] [] [3,271,13,3,3,3,5,3,3,29,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_131071 : Empty ⟨131071,18205183929287238322862447,618970019642690137449562112,309488126797883051488661599,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(131071,1)] [312643,524287,770047] [3,0,3,11,3,13,317,3,5,3,3,19,3,5,3,43,3,7,3,5,3,11,3,5,3,29,11,3,0,3,3,3,23,3,0,3,5,67,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071_770047

theorem sub_43_47_277_1663_5503_8191_16381_71167_312643_524287_1048573 : Empty ⟨1048573,582566800287912733615850743,19807040628566084398385987584,9903635604894516471469462631,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(312643,1),(1048573,1)] [] [3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_312643 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_312643_524287 : Empty ⟨524287,291283677934248643984971517,9903520314283042199192993792,4951822524882226947744515789,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(312643,1),(524287,1)] [1048573] [3,0,5,3,5,3,3,43,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_312643_524287_1048573

theorem sub_43_47_277_1663_5503_8191_16381_71167_312643 : Empty ⟨312643,555580584554354092291,18889465931478580854784,9444869937424019568947,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(16381,1),(71167,1),(312643,1)] [524287] [0,5,5,19,3,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_312643_524287

theorem sub_43_47_277_1663_5503_8191_16381_71167_524287_770047_1048573 : Empty ⟨1048573,2386198147536814955299191676861,81129638414606681695789005144064,40565368508125854240086258506637,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(770047,1),(1048573,1)] [] [3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_770047 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_524287_770047 : Empty ⟨770047,1193100211599606419838148900159,40564819207303340847894502572032,20282703597193309137248531302703,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(524287,1),(770047,1)] [1048573] [3,0,3,3,5,3,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_524287_770047_1048573

theorem sub_43_47_277_1663_5503_8191_16381_71167_524287_1048573 : Empty ⟨1048573,145642165912249905394166861,4951760157141521099596496896,2475916820508248391700836637,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(1048573,1)] [] [3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167_524287 : Empty ⟨524287,72821152403920152578210159,2475880078570760549798248448,1237959590866642593829572703,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(524287,1)] [770047,1048573] [3,0,5,3,3,43,5,5,3,29,0,23,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_524287_770047
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_524287_1048573

theorem sub_43_47_277_1663_5503_8191_16381_71167_770047 : Empty ⟨770047,2275662397884377106123457,77371252455336267181195264,38686260764034410804098769,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(71167,1),(770047,1)] [] [5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_71167 : Empty ⟨71167,138895590399762253457,4722366482869645213696,2361225036795958308769,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(16381,1),(71167,1)] [131071,312643,524287,770047] [0,3,0,317,3,5,7,3,19,3,5,3,43,3,7,3,5,11,3,5,3,11,3,0,3,3,0,3,3,67,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_71167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_131071
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167_770047

theorem sub_43_47_277_1663_5503_8191_16381_104527_131071_524287_1048573 : Empty ⟨1048573,596548435472750698092788964013,20282409603651670423947251286016,10141323403036761867577412388221,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(104527,1),(131071,1),(1048573,1)] [] [3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_104527 | exact prime_131071 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_104527_131071_524287 : Empty ⟨524287,298274502193649889183656309647,10141204801825835211973625643008,5070666537292048116122157263999,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(104527,1),(131071,1),(524287,1)] [1048573] [3,0,13,5,3,43,3,5,5,3,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_104527 | exact prime_131071 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_104527_131071_524287_1048573

theorem sub_43_47_277_1663_5503_8191_16381_104527_131071 : Empty ⟨131071,568914549080274523655281,19342813113834066795298816,9671547334364666902139777,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(104527,1),(131071,1)] [524287] [3,0,3,11,3,13,13,3,5,3,19,3,5,3,43,7,3,5,11,3,5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_104527 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_104527_131071_524287

theorem sub_43_47_277_1663_5503_8191_16381_104527_524287 : Empty ⟨524287,2275671217841092912876657,77371252455336267181195264,38686410703298579518903169,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(104527,1),(524287,1)] [] [43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_104527 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_104527 : Empty ⟨104527,4340506664939418511,147573952589676412928,73788613303970114687,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(16381,1),(104527,1)] [131071,524287] [0,3,0,13,3,7,3,19,5,3,3,7,3,11,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_104527) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_104527_131071
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_104527_524287

theorem sub_43_47_277_1663_5503_8191_16381_131071_312643_524287 : Empty ⟨524287,74569100427477154554636756319,2535301200456458802993406410752,1267674707267111627428824857423,false⟩ := by
  apply witness_split _ [(139,1),(277,1),(5503,1),(16381,1),(131071,1),(312643,1),(524287,1)] [] [5,43,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_131071_312643 : Empty ⟨312643,142229543031731007167137,4835703278458516698824704,2417902231539427121841329,false⟩ := by
  apply witness_split _ [(139,1),(277,1),(5503,1),(16381,1),(131071,1),(312643,1)] [524287] [0,5,3,19,3,43,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_131071_312643_524287

theorem sub_43_47_277_1663_5503_8191_16381_131071_524287_770047 : Empty ⟨770047,305435615650589596506670732425013,10384593717069655257060992658440192,5192405466060023140613402451225221,false⟩ := by
  apply witness_split _ [(139,1),(277,1),(1663,1),(5503,1),(16381,1),(131071,1),(524287,1),(770047,1)] [] [5,29,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381_131071_524287 : Empty ⟨524287,18642334734863860304388595013,633825300114114700748351602688,316919690492685625174606115221,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(277,1),(1663,1),(5503,1),(16381,1),(131071,1),(524287,1)] [770047] [43,5,5,0,3,5,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_131071 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_131071_524287_770047

theorem sub_43_47_277_1663_5503_8191_16381_131071 : Empty ⟨131071,35557499489523601203899,1208925819614629174706176,604477491321901220466283,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(277,1),(1663,1),(5503,1),(16381,1),(131071,1)] [312643,524287] [3,0,11,3,3,19,5,3,43,7,3,11,3,5,11,3,3,3,0,3,67,3,3,23,3,277,3,17,3,3,293] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_131071_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_131071_524287

theorem sub_43_47_277_1663_5503_8191_16381_312643 : Empty ⟨312643,1085133576700650847,36893488147419103232,18447270803911064399,false⟩ := by
  apply witness_split _ [(139,1),(277,1),(5503,1),(16381,1),(312643,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_277 | exact prime_5503 | exact prime_16381 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_16381 : Empty ⟨16381,271284261884960069,9223372036854775808,4611832452044321173,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(277,1),(1663,1),(5503,1),(16381,1)] [17791,71167,104527,131071,312643] [3,7,3,0,3,181,3,7,3,3,7,3,5,3,3,5,3,7,3,3,5,3,11,3,3,17,3,11,3,3,0,3,5,3,67,3,0,3,0,3,23,277,5,3,17,7,3,0,3,293] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_17791
  · rw [take_by_shift _ 71167 9 139 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_71167
  · rw [take_by_shift _ 104527 4 6533 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_104527
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_131071
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_16381_312643

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524221_524287_1048573 : Empty ⟨1048573,4886917244704368694395340657181713,166153499473114484112975882535043072,83077593159974267804720791172089121,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(312643,1),(524221,1),(1048573,1)] [] [3,3,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_524221 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524221_524287 : Empty ⟨524287,2443460952622582642961863377305947,83076749736557242056487941267521536,41538836194583904930351677414201099,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(312643,1),(524221,1),(524287,1)] [1048573] [3,0,17,5,3,3,5,13,43,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524221_524287_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524221 : Empty ⟨524221,4660540796591528386097430181,158456325028528675187087900672,79229193542055982563656313077,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(312643,1),(524221,1)] [524287] [0,3,17,5,3,5,3,13,43,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_312643 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524221_524287

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524287_1048573 : Empty ⟨1048573,2443463283475302940661776493109883,83076749736557242056487941267521536,41538875819080149991250200382868011,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(262111,1),(312643,1),(1048573,1)] [] [3,3,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_312643 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524287 : Empty ⟨524287,1221732806875073221273808129947177,41538374868278621028243970633760768,20769457716876244761654738209102009,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(262111,1),(312643,1),(524287,1)] [1048573] [3,0,5,3,3,3,5,13,43,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524287_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643 : Empty ⟨312643,2330274843501885839766784471,79228162514264337593543950336,39614672339532059276035336007,false⟩ := by
  apply witness_split _ [(277,1),(5503,1),(131071,1),(142327,1),(262111,1),(312643,1)] [524221,524287] [0,3,5,0,3,3,3,13,3,43,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_312643_524287

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287_770047_1048573 : Empty ⟨1048573,20016851064489384041931852941370385051,680564733841876926926749214863536422912,340286468096319528712841500003296545867,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(524221,1),(770047,1),(1048573,1)] [] [3,271,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_524221 | exact prime_770047 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287_770047 : Empty ⟨770047,10008435077050377695393954815804197769,340282366920938463463374607431768211456,170143396309856420821697231868671362073,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(524221,1),(524287,1),(770047,1)] [1048573] [3,0,17,5,13,3,5,3,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_524221 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287_770047_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287_1048573 : Empty ⟨1048573,1221733218921703545330086459975051,41538374868278621028243970633760768,20769464721668960270611469819575867,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(524221,1),(1048573,1)] [] [3,5,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_524221 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287 : Empty ⟨524287,610867192030314710249524868407769,20769187434139310514121985316880384,10384742264515350074241922762932073,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(524221,1),(524287,1)] [770047,1048573] [3,0,17,3,5,13,43,5,5,3,29,0,23,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287_770047
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_770047 : Empty ⟨770047,19089611371348856056690238010487,649037107316853453566312041152512,324523393312930552963734046178279,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(524221,1),(770047,1)] [] [3,17,5,13,5,3,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_524221 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221 : Empty ⟨524221,1165138925875168963276840487,39614081257132168796771975168,19807361739877872375706288279,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(524221,1)] [524287,770047] [0,3,17,3,3,13,43,5,5,29,0,23,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524221_770047

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287_770047_1048573 : Empty ⟨1048573,10008444624241258821403186645165937641,340282366920938463463374607431768211456,170143558612101399963854172967820939897,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(262111,1),(770047,1),(1048573,1)] [] [3,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_770047 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287_770047 : Empty ⟨770047,5004227084532576047349123538975458979,170141183460469231731687303715884105728,85071860437053792804935100162582802643,false⟩ := by
  apply witness_split _ [(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(262111,1),(524287,1),(770047,1)] [1048573] [3,0,3,5,13,5,3,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287_770047_1048573

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287_1048573 : Empty ⟨1048573,610867774745358613962459138627641,20769187434139310514121985316880384,10384752170671096437361805356669897,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(262111,1),(1048573,1)] [] [3,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_1048573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287 : Empty ⟨524287,305434178657966428315945398568979,10384593717069655257060992658440192,5192381037185429281371071775672643,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1663,1),(5503,1),(131071,1),(142327,1),(262111,1),(524287,1)] [770047,1048573] [3,0,3,3,5,13,43,5,5,3,29,0,23,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1663 | exact prime_5503 | exact prime_131071 | exact prime_142327 | exact prime_262111 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287_770047
  · rw [take_by_shift _ 1048573 1 524287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_5503_8191_17791_131071_142327_262111_524287_1048573
end Core3139HeightTwoLeaves
