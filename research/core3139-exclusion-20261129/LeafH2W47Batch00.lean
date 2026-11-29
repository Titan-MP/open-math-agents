import LeafH2Step
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139LowSeed Core3139LowFrontier
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
theorem sub_43_47_103 : Empty ⟨103,4021917323,137438953472,68372594491,false⟩ := by
  exact @above ⟨103,4021917323,137438953472,68372594491,false⟩ (by decide)

theorem sub_43_47_127 : Empty ⟨127,64467820391,2199023255552,1095952946647,false⟩ := by
  exact @above ⟨127,64467820391,2199023255552,1095952946647,false⟩ (by decide)

theorem sub_43_47_277_751 : Empty ⟨751,16163905927,549755813888,274786400759,false⟩ := by
  exact @above ⟨751,16163905927,549755813888,274786400759,false⟩ (by decide)

theorem sub_43_47_277_1117_4447 : Empty ⟨4447,64669265681,2199023255552,1099377516577,false⟩ := by
  exact @above ⟨4447,64669265681,2199023255552,1099377516577,false⟩ (by decide)

theorem sub_43_47_277_1117_8191 : Empty ⟨8191,16557033454427,562949953421312,281469568725259,false⟩ := by
  exact @above ⟨8191,16557033454427,562949953421312,281469568725259,false⟩ (by decide)

theorem sub_43_47_277_1117_8863 : Empty ⟨8863,64676510543,2199023255552,1099500679231,false⟩ := by
  exact @above ⟨8863,64676510543,2199023255552,1099500679231,false⟩ (by decide)

theorem sub_43_47_277_1117_17791_131071_142327 : Empty ⟨142327,271284329771728391,9223372036854775808,4611833606119382647,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1117,1),(131071,1),(142327,1)] [] [3,281,11,5,3,3,11,3,5,3,67,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1117 | exact prime_131071 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1117_17791_131071 : Empty ⟨131071,33910779479429903,1152921504606846976,576483251150308351,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1117,1),(17791,1),(131071,1)] [142327] [3,11,0,3,5,3,11,3,11,5,67] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1117 | exact prime_17791 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1117_17791_131071_142327

theorem sub_43_47_277_1117_17791_142327 : Empty ⟨142327,2069750972921,70368744177664,35185766539657,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1117,1),(142327,1)] [] [3,281,5,3,3,11,5,67] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1117 | exact prime_142327) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1117_17791 : Empty ⟨17791,258720689393,8796093022208,4398251719681,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1117,1),(17791,1)] [131071,142327] [7,3,0,7,3,0,3,31,3,5,5,3,11,3,17,3,11,3,5,3,5,3,67] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1117 | exact prime_17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1117_17791_131071
  · rw [take_by_shift _ 142327 3 17791 (by decide) (by decide)]
    exact @sub_43_47_277_1117_17791_142327

theorem sub_43_47_277_1117_71167_131071 : Empty ⟨131071,135648836108852111,4611686018427387904,2306030213850485887,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1117,1),(71167,1),(131071,1)] [] [317,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1117 | exact prime_71167 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1117_71167 : Empty ⟨71167,1034926384241,35184372088832,17593748532097,false⟩ := by
  apply witness_split _ [(47,1),(277,1),(1117,1),(71167,1)] [131071] [0,3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_277 | exact prime_1117 | exact prime_71167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 131071 17 1 (by decide) (by decide)]
    exact @sub_43_47_277_1117_71167_131071

theorem sub_43_47_277_1117_104527 : Empty ⟨104527,32341594543,1099511627776,549807107231,false⟩ := by
  apply witness_split _ [(277,1),(1117,1),(104527,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact prime_277 | exact prime_1117 | exact prime_104527) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1117 : Empty ⟨1117,2021368997,68719476736,34363272949,false⟩ := by
  apply witness_split _ [(139,1),(47,1),(277,1),(1117,1)] [4447,8191,8863,17791,71167,104527] [23,3,0,3,7,3,7,3,5,3,31,3,5,3,0,3,5,3,3,31,3,53,3,17,3,3,3,5,3,3,0,3,0,3,0,5,3,7,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_139 | exact prime_47 | exact prime_277 | exact prime_1117) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @sub_43_47_277_1117_4447
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @sub_43_47_277_1117_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @sub_43_47_277_1117_8863
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @sub_43_47_277_1117_17791
  · rw [take_by_shift _ 71167 9 139 (by decide) (by decide)]
    exact @sub_43_47_277_1117_71167
  · rw [take_by_shift _ 104527 4 6533 (by decide) (by decide)]
    exact @sub_43_47_277_1117_104527

theorem sub_43_47_277_1663_4447_5503 : Empty ⟨5503,529829967339077,18014398509481984,9007109444764309,false⟩ := by
  exact @above ⟨5503,529829967339077,18014398509481984,9007109444764309,false⟩ (by decide)

theorem sub_43_47_277_1663_4447_8191_8863 : Empty ⟨8863,1085034050520751973,36893488147419103232,18445578858852783541,false⟩ := by
  exact @above ⟨8863,1085034050520751973,36893488147419103232,18445578858852783541,false⟩ (by decide)

theorem sub_43_47_277_1663_4447_8191_8893 : Empty ⟨8893,67814653966284773,2305843009213693952,1152849117426841141,false⟩ := by
  exact @above ⟨8893,67814653966284773,2305843009213693952,1152849117426841141,false⟩ (by decide)

theorem sub_43_47_277_1663_4447_8191_16381 : Empty ⟨16381,67818139539196997,2305843009213693952,1152908372166348949,false⟩ := by
  exact @above ⟨16381,67818139539196997,2305843009213693952,1152908372166348949,false⟩ (by decide)

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643_524221_524287 : Empty ⟨524287,9544810846195158208089533119861,324518553658426726783156020576256,162261784385317689537522063037637,false⟩ := by
  apply witness_split _ [(4447,1),(131071,1),(190573,1),(312643,1),(524221,1),(524287,1)] [] [5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_312643 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643_524221 : Empty ⟨524221,18205316641830062938981003,618970019642690137449562112,309490382911111069962677051,false⟩ := by
  apply witness_split _ [(4447,1),(131071,1),(190573,1),(312643,1),(524221,1)] [524287] [0,5,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_312643 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643_524221_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643_524287 : Empty ⟨524287,4772414526901934705173115185351,162259276829213363391578010288128,81131046957332889987942958150967,false⟩ := by
  apply witness_split _ [(4447,1),(131071,1),(190573,1),(262111,1),(312643,1),(524287,1)] [] [5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_262111 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643 : Empty ⟨312643,9102675685076942028265273,309485009821345068724781056,154745486646308014480509641,false⟩ := by
  apply witness_split _ [(4447,1),(131071,1),(190573,1),(262111,1),(312643,1)] [524221,524287] [0,5,0,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221_524287_770047 : Empty ⟨770047,39095619504105038324227411268799847,1329227995784915872903807060280344576,664625531569785651511865991569597399,false⟩ := by
  apply witness_split _ [(1663,1),(4447,1),(131071,1),(190573,1),(524221,1),(524287,1),(770047,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_524221 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221_524287 : Empty ⟨524287,2386210343904900351846950029847,81129638414606681695789005144064,40565575846383305981398150507399,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(131071,1),(190573,1),(524221,1),(524287,1)] [770047] [3,5,5,0,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221_524287_770047

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221_770047 : Empty ⟨770047,74569118639418941007935369881,2535301200456458802993406410752,1267675016870121997134901287977,false⟩ := by
  apply witness_split _ [(1663,1),(4447,1),(131071,1),(190573,1),(524221,1),(770047,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_524221 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221 : Empty ⟨524221,4551343718049275209659881,154742504910672534362390528,77372843206837678564217977,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(131071,1),(190573,1),(524221,1)] [524287,770047] [0,3,3,5,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221_524287
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221_770047

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524287_770047 : Empty ⟨770047,19547847041306005864323579168092077,664613997892457936451903530140172288,332313399702202099693500845857565309,false⟩ := by
  apply witness_split _ [(1663,1),(4447,1),(131071,1),(190573,1),(262111,1),(524287,1),(770047,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_262111 | exact prime_524287 | exact prime_770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524287 : Empty ⟨524287,1193107447910818788493700022077,40564819207303340847894502572032,20282826614483919404392900375309,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(131071,1),(190573,1),(262111,1),(524287,1)] [770047] [3,5,5,0,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_262111 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524287_770047

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_262111 : Empty ⟨262111,2275676200079000220287171,77371252455336267181195264,38686495401343003744881907,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(131071,1),(190573,1),(262111,1)] [312643,524221,524287] [3,0,0,5,11,3,3,5,3,3,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_131071 | exact prime_190573 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_312643
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_312643_524287 : Empty ⟨524287,149138522953457684607181638631,5070602400912917605986812821504,2535354890208780638322087856727,false⟩ := by
  apply witness_split _ [(4447,1),(8191,1),(131071,1),(190573,1),(312643,1),(524287,1)] [] [5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_8191 | exact prime_131071 | exact prime_190573 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_312643 : Empty ⟨312643,284459700418773848306713,9671406556917033397649408,4835814907119155421214121,false⟩ := by
  apply witness_split _ [(4447,1),(8191,1),(131071,1),(190573,1),(312643,1)] [524287] [0,5,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_8191 | exact prime_131071 | exact prime_190573 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_312643_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573_524287 : Empty ⟨524287,37284749994611125426067188637,1267650600228229401496703205376,633840749908389132243142206829,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(8191,1),(131071,1),(190573,1),(524287,1)] [] [5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_8191 | exact prime_131071 | exact prime_190573 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_190573 : Empty ⟨190573,71115152568366420350051,2417851639229258349412352,1208957593662229145950867,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(8191,1),(131071,1),(190573,1)] [262111,312643,524287] [3,0,5,11,3,0,3,3,5,7,3,11,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_8191 | exact prime_131071 | exact prime_190573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_312643
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111_312643_524221_524287 : Empty ⟨524287,4772430465498250225237716478159,162259276829213363391578010288128,81131317913470253829041180128703,false⟩ := by
  apply witness_split _ [(4447,1),(95287,1),(131071,1),(312643,1),(524221,1),(524287,1)] [] [5,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_312643 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111_312643_524221 : Empty ⟨524221,9102706085594817772017457,309485009821345068724781056,154746003455111902124296769,false⟩ := by
  apply witness_split _ [(4447,1),(95287,1),(131071,1),(312643,1),(524221,1)] [524287] [0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_312643 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111_312643_524221_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111_312643_524287 : Empty ⟨524287,2386219784675188259889022194469,81129638414606681695789005144064,40565736339478200418113377305973,false⟩ := by
  apply witness_split _ [(4447,1),(95287,1),(131071,1),(262111,1),(312643,1),(524287,1)] [] [5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_262111 | exact prime_312643 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111_312643 : Empty ⟨312643,4551361724923921935674587,154742504910672534362390528,77373149323706672906467979,false⟩ := by
  apply witness_split _ [(4447,1),(95287,1),(131071,1),(262111,1),(312643,1)] [524221,524287] [0,0,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111_312643_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111_312643_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111_524221_524287 : Empty ⟨524287,1193111432572642713429711068693,40564819207303340847894502572032,20282894353734926128305088167781,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(95287,1),(131071,1),(524221,1),(524287,1)] [] [5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_524221 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111_524221 : Empty ⟨524221,2275683800232778446594539,77371252455336267181195264,38686624603957233592107163,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(95287,1),(131071,1),(524221,1)] [524287] [0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_524221) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111_524221_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111_524287 : Empty ⟨524287,596556854271477018776002865063,20282409603651670423947251286016,10141466522615109319192048706071,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(95287,1),(131071,1),(262111,1),(524287,1)] [] [5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_262111 | exact prime_524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071_262111 : Empty ⟨262111,1137844070654960010025049,38685626227668133590597632,19343349201134320170425833,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(95287,1),(131071,1),(262111,1)] [312643,524221,524287] [3,0,0,11,3,3,3,5,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_95287 | exact prime_131071 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111_312643
  · rw [take_by_shift _ 524221 1 262111 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111_524221
  · rw [take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111_524287

theorem sub_43_47_277_1663_4447_8191_95287_131071_312643 : Empty ⟨312643,142230596536779626093947,4835703278458516698824704,2417920141125253643597099,false⟩ := by
  apply witness_split _ [(4447,1),(8191,1),(95287,1),(131071,1),(312643,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_8191 | exact prime_95287 | exact prime_131071 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_131071 : Empty ⟨131071,35557762866628174483769,1208925819614629174706176,604481968732678966224073,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(8191,1),(95287,1),(131071,1)] [190573,262111,312643] [3,11,0,3,0,7,3,7,3,11,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_8191 | exact prime_95287 | exact prime_131071) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 190573 1 95287 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_190573
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_131071_312643

theorem sub_43_47_277_1663_4447_8191_95287_190573_262111_312643 : Empty ⟨312643,69448433940970481863,2361183241434822606848,1180623376996498191671,false⟩ := by
  apply witness_split _ [(4447,1),(190573,1),(262111,1),(312643,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_190573 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_190573_262111 : Empty ⟨262111,17362164018577719101,590295810358705651712,295156788315821224717,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(190573,1),(262111,1)] [312643] [3,5,3,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_190573 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_190573_262111_312643

theorem sub_43_47_277_1663_4447_8191_95287_190573_312643 : Empty ⟨312643,2170271840596118503,73786976294838206464,36894621290134014551,false⟩ := by
  apply witness_split _ [(4447,1),(8191,1),(190573,1),(312643,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_8191 | exact prime_190573 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_190573 : Empty ⟨190573,542569695572372381,18446744073709551616,9223684824730330477,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(8191,1),(190573,1)] [262111,312643] [3,5,0,3,7,11,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_8191 | exact prime_190573) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 262111 5 8191 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_190573_262111
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_190573_312643

theorem sub_43_47_277_1663_4447_8191_95287_262111_312643 : Empty ⟨312643,34724399180016341797,1180591620717411303424,590314786060277810549,false⟩ := by
  apply witness_split _ [(4447,1),(95287,1),(262111,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_95287 | exact prime_262111 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem sub_43_47_277_1663_4447_8191_95287_262111 : Empty ⟨262111,8681127561817335719,295147905179352825856,147579168550894707223,false⟩ := by
  apply witness_split _ [(47,1),(1663,1),(4447,1),(95287,1),(262111,1)] [312643] [3,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_47 | exact prime_1663 | exact prime_4447 | exact prime_95287 | exact prime_262111) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 312643 2 78161 (by decide) (by decide)]
    exact @sub_43_47_277_1663_4447_8191_95287_262111_312643

theorem sub_43_47_277_1663_4447_8191_95287_312643 : Empty ⟨312643,1085141614367629957,36893488147419103232,18447407444249709269,false⟩ := by
  apply witness_split _ [(4447,1),(8191,1),(95287,1),(312643,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact prime_4447 | exact prime_8191 | exact prime_95287 | exact prime_312643) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h
end Core3139HeightTwoLeaves
