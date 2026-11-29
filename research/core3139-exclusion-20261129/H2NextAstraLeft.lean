import H2NextAstraDeep

/-! Explicit proper-divisor certificates for the left eighth-prime
branch of the registered height-two leaf. Search and capacity credits follow
the parent module. -/
namespace Core3139HeightTwoLeaves.NextLeft
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139Candidates
open NextDeep
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option Elab.async false
private theorem pr103 : Nat.Prime 103 := by norm_num1
private theorem pr127 : Nat.Prime 127 := by norm_num1
private theorem pr139 : Nat.Prime 139 := by norm_num1
private theorem pr257 : Nat.Prime 257 := by norm_num1
private theorem pr277 : Nat.Prime 277 := by norm_num1
private theorem pr8191 : Nat.Prime 8191 := by norm_num1
private theorem pr8863 : Nat.Prime 8863 := by norm_num1
private theorem pr13183 : Nat.Prime 13183 := by norm_num1
private theorem pr16381 : Nat.Prime 16381 := by norm_num1
private theorem pr16447 : Nat.Prime 16447 := by norm_num1
private theorem pr17791 : Nat.Prime 17791 := by norm_num1
private theorem pr26161 : Nat.Prime 26161 := by norm_num1
private theorem pr52321 : Nat.Prime 52321 := by norm_num1

private theorem node823 : Empty ⟨823,1034263620191,35184372088832,17582481543247,false⟩ := by
  exact @above ⟨823,1034263620191,35184372088832,17582481543247,false⟩ (by decide)

private theorem node8191_8863_13183_16381_16447_17791 : Empty ⟨17791,71125639588334317228771,2417851639229258349412352,1209135873001683392889107,false⟩ := by
  apply witness_split _ [(127,1),(8863,1),(13183,1),(16381,1),(16447,1),(17791,1)] [] [7,3,7,3,7,3,181,3,5,3,3,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr8863 | exact pr13183 | exact pr16381 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_13183_16381_16447 : Empty ⟨16447,555700292438787594559,18889465931478580854784,9446904971459389107503,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(8863,1),(13183,1),(16381,1),(16447,1)] [17791] [7,3,7,3,181,3,5,3,5,3,3,7,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr8863 | exact pr13183 | exact pr16381 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_13183_16381_16447_17791

private theorem node8191_8863_13183_16381_17791 : Empty ⟨17791,1111405689438920139101,37778931862957161709568,18893896720461642364717,false⟩ := by
  apply witness_split _ [(127,1),(257,1),(8863,1),(13183,1),(16381,1),(17791,1)] [] [7,3,7,181,3,5,3,3,3,11,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr257 | exact pr8863 | exact pr13183 | exact pr16381 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_13183_16381 : Empty ⟨16381,8683344996459440129,295147905179352825856,147616864939810482193,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(257,1),(8863,1),(13183,1),(16381,1)] [16447,17791] [3,7,181,5,3,5,3,0,3,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr257 | exact pr8863 | exact pr13183 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_8863_13183_16381_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_13183_16381_17791

private theorem node8191_8863_13183_16447_17791 : Empty ⟨17791,35564990773948256664481,1208925819614629174706176,604604843157120363296177,false⟩ := by
  apply witness_split _ [(127,1),(8191,1),(8863,1),(13183,1),(16447,1),(17791,1)] [] [7,3,7,7,3,5,3,3,3,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr8191 | exact pr8863 | exact pr13183 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_13183_16447 : Empty ⟨16447,277867107952268432149,9444732965739290427392,4723740835188563346533,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(8191,1),(8863,1),(13183,1),(16447,1)] [17791] [7,7,5,3,5,3,3,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr8191 | exact pr8863 | exact pr13183 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_13183_16447_17791

private theorem node8191_8863_13183_17791 : Empty ⟨17791,555736768341016718111,18889465931478580854784,9447525061797284207887,false⟩ := by
  apply witness_split _ [(127,1),(257,1),(8191,1),(8863,1),(13183,1),(17791,1)] [] [7,7,5,3,3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr257 | exact pr8191 | exact pr8863 | exact pr13183 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_13183 : Empty ⟨13183,4341937541419893419,147573952589676412928,73812938204138188123,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(257,1),(8191,1),(8863,1),(13183,1)] [16381,16447,17791] [3,7,5,5,3,0,3,0,3,5,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr257 | exact pr8191 | exact pr8863 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node8191_8863_13183_16381
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_8863_13183_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_13183_17791

private theorem node8191_8863_16381_16447_17791_26161_52321 : Empty ⟨52321,2222717391881598773251,75557863725914323419136,37786195661987179145267,false⟩ := by
  apply witness_split _ [(8863,1),(16381,1),(16447,1),(17791,1),(52321,1)] [] [3,3,3,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8863 | exact pr16381 | exact pr16447 | exact pr17791 | exact pr52321) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_16381_16447_17791_26161 : Empty ⟨26161,1111379937100103314291,37778931862957161709568,18893458930701756342947,false⟩ := by
  apply witness_split _ [(8863,1),(16381,1),(16447,1),(17791,1),(26161,1)] [52321] [7,3,0,7,7,3,181,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8863 | exact pr16381 | exact pr16447 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 52321 1 26161 (by decide) (by decide)]
    exact @node8191_8863_16381_16447_17791_26161_52321

private theorem node8191_8863_16381_16447_17791 : Empty ⟨17791,555711209709355584811,18889465931478580854784,9447090565059044941787,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(8863,1),(16381,1),(16447,1),(17791,1)] [26161] [7,7,7,181,3,3,3,5,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr8863 | exact pr16381 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_16381_16447_17791_26161

private theorem node8191_8863_16381_16447_26161_52321 : Empty ⟨52321,17365955678238560479,590295810358705651712,295221246530055528143,false⟩ := by
  apply witness_split _ [(139,1),(8863,1),(16381,1),(16447,1),(52321,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr8863 | exact pr16381 | exact pr16447 | exact pr52321) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_16381_16447_26161 : Empty ⟨26161,8683143795003898639,295147905179352825856,147613444515066276863,false⟩ := by
  apply witness_split _ [(139,1),(8863,1),(16381,1),(16447,1),(26161,1)] [52321] [7,0,7,181,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr8863 | exact pr16381 | exact pr16447 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 52321 1 26161 (by decide) (by decide)]
    exact @node8191_8863_16381_16447_26161_52321

private theorem node8191_8863_16381_16447 : Empty ⟨16447,4341737853386567719,147573952589676412928,73809543507571651223,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(8863,1),(16381,1),(16447,1)] [17791,26161] [7,7,181,5,3,3,3,0,3,0,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr8863 | exact pr16381 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_16381_16447_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_16381_16447_26161

private theorem node8191_8863_16381_17791_26161 : Empty ⟨26161,17366367351780054221,590295810358705651712,295228244980260921757,false⟩ := by
  apply witness_split _ [(257,1),(8863,1),(16381,1),(17791,1),(26161,1)] [] [7,7,181,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr257 | exact pr8863 | exact pr16381 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_16381_17791 : Empty ⟨17791,8683515589183704341,295147905179352825856,147619765016122973797,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(257,1),(8863,1),(16381,1),(17791,1)] [26161] [7,7,181,3,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr257 | exact pr8863 | exact pr16381 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_16381_17791_26161

private theorem node8191_8863_16381_26161 : Empty ⟨26161,135682370968322609,4611686018427387904,2306600306461484353,false⟩ := by
  apply witness_split _ [(139,1),(257,1),(8863,1),(16381,1),(26161,1)] [] [7,181,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr257 | exact pr8863 | exact pr16381 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_16381 : Empty ⟨16381,67843778702520089,2305843009213693952,1153344237942841513,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(257,1),(8863,1),(16381,1)] [16447,17791,26161] [3,7,181,5,3,0,3,3,3,0,0,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr257 | exact pr8863 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_8863_16381_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_16381_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_16381_26161

private theorem node8191_8863_16447_17791_26161 : Empty ⟨26161,555723891385565365201,18889465931478580854784,9447306153554611208417,false⟩ := by
  apply witness_split _ [(8191,1),(8863,1),(16447,1),(17791,1),(26161,1)] [] [7,7,7,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8191 | exact pr8863 | exact pr16447 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_16447_17791 : Empty ⟨17791,277872566920782100921,9444732965739290427392,4723833637653295715657,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(8191,1),(8863,1),(16447,1),(17791,1)] [26161] [7,7,7,3,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr8191 | exact pr8863 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_16447_17791_26161

private theorem node8191_8863_16447_26161 : Empty ⟨26161,4341836934550817029,147573952589676412928,73811227887363889493,false⟩ := by
  apply witness_split _ [(139,1),(8191,1),(8863,1),(16447,1),(26161,1)] [] [7,7,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr8191 | exact pr8863 | exact pr16447 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_16447 : Empty ⟨16447,2171001450283216909,73786976294838206464,36907024654814687453,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(8191,1),(8863,1),(16447,1)] [17791,26161] [7,7,5,3,3,3,3,0,0,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr8191 | exact pr8863 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_16447_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_16447_26161

private theorem node8191_8863_17791_26161 : Empty ⟨26161,8683713752422344431,295147905179352825856,147623133791179855327,false⟩ := by
  apply witness_split _ [(257,1),(8191,1),(8863,1),(17791,1),(26161,1)] [] [7,7,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr257 | exact pr8191 | exact pr8863 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863_17791 : Empty ⟨17791,4342022842989055751,147573952589676412928,73814388330813947767,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(257,1),(8191,1),(8863,1),(17791,1)] [26161] [7,7,3,3,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr257 | exact pr8191 | exact pr8863 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_17791_26161

private theorem node8191_8863_26161 : Empty ⟨26161,67845326939840699,2305843009213693952,1153370557977291883,false⟩ := by
  apply witness_split _ [(139,1),(257,1),(8191,1),(8863,1),(26161,1)] [] [7,3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr257 | exact pr8191 | exact pr8863 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_8863 : Empty ⟨8863,33923960158252979,1152921504606846976,576707322690300643,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(257,1),(8191,1),(8863,1)] [13183,16381,16447,17791,26161] [3,7,5,3,0,3,0,3,5,3,0,3,0,3,0,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr257 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 13183 7 103 (by decide) (by decide)]
    exact @node8191_8863_13183
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node8191_8863_16381
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_8863_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_8863_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_8863_26161

private theorem node8191_13183_16381_16447_17791 : Empty ⟨17791,2222927018613179044609,75557863725914323419136,37789759316424043758353,false⟩ := by
  apply witness_split _ [(127,1),(277,1),(13183,1),(16381,1),(16447,1),(17791,1)] [] [7,7,7,181,5,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr277 | exact pr13183 | exact pr16381 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_13183_16381_16447 : Empty ⟨16447,17367593479131689461,590295810358705651712,295249089145238720837,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(277,1),(13183,1),(16381,1),(16447,1)] [17791] [7,7,181,5,3,5,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr277 | exact pr13183 | exact pr16381 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_13183_16381_16447_17791

private theorem node8191_13183_16381_17791 : Empty ⟨17791,34735346493803551679,1180591620717411303424,590500890394660378543,false⟩ := by
  apply witness_split _ [(127,1),(257,1),(277,1),(13183,1),(16381,1),(17791,1)] [] [7,7,181,5,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr257 | exact pr277 | exact pr13183 | exact pr16381 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_13183_16381 : Empty ⟨16381,271385147694828491,9223372036854775808,4613547510812084347,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(257,1),(277,1),(13183,1),(16381,1)] [16447,17791] [3,7,181,5,3,5,0,3,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr257 | exact pr277 | exact pr13183 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_13183_16381_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_13183_16381_17791

private theorem node8191_13183_16447_17791 : Empty ⟨17791,1111531360079393782699,37778931862957161709568,18896033121349694305883,false⟩ := by
  apply witness_split _ [(127,1),(277,1),(8191,1),(13183,1),(16447,1),(17791,1)] [] [7,7,7,5,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr277 | exact pr8191 | exact pr13183 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_13183_16447 : Empty ⟨16447,8684326853523452071,295147905179352825856,147633556509898685207,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(277,1),(8191,1),(13183,1),(16447,1)] [17791] [7,7,5,3,3,5,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr277 | exact pr8191 | exact pr13183 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_13183_16447_17791

private theorem node8191_13183_17791 : Empty ⟨17791,17368733479686520469,590295810358705651712,295268469154670847973,false⟩ := by
  apply witness_split _ [(127,1),(257,1),(277,1),(8191,1),(13183,1),(17791,1)] [] [7,7,5,3,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr257 | exact pr277 | exact pr8191 | exact pr13183 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_13183 : Empty ⟨13183,135700857381621401,4611686018427387904,2306914575487563817,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(257,1),(277,1),(8191,1),(13183,1)] [16381,16447,17791] [3,7,5,0,3,3,0,3,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr257 | exact pr277 | exact pr8191 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node8191_13183_16381
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_13183_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_13183_17791

private theorem node8191_16381_16447_17791_26161 : Empty ⟨26161,34734541642415504689,1180591620717411303424,590487207921063579713,false⟩ := by
  apply witness_split _ [(277,1),(16381,1),(16447,1),(17791,1),(26161,1)] [] [7,7,7,181,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr16381 | exact pr16447 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_16381_16447_17791 : Empty ⟨17791,17367934682330079769,590295810358705651712,295254889599611356073,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(277,1),(16381,1),(16447,1),(17791,1)] [26161] [7,7,7,181,5,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr277 | exact pr16381 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_16381_16447_17791_26161

private theorem node8191_16381_16447_26161 : Empty ⟨26161,271378859439927781,9223372036854775808,4613440610478772277,false⟩ := by
  apply witness_split _ [(139,1),(277,1),(16381,1),(16447,1),(26161,1)] [] [7,7,181,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr16381 | exact pr16447 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_16381_16447 : Empty ⟨16447,135694616426501101,4611686018427387904,2306808479250518717,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(277,1),(16381,1),(16447,1)] [17791,26161] [7,7,181,3,5,3,3,0,0,3,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr277 | exact pr16381 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_16381_16447_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_16381_16447_26161

private theorem node8191_16381_17791_26161 : Empty ⟨26161,542760211716470159,18446744073709551616,9226923599179992703,false⟩ := by
  apply witness_split _ [(257,1),(277,1),(16381,1),(17791,1),(26161,1)] [] [7,7,181,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr257 | exact pr277 | exact pr16381 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_16381_17791 : Empty ⟨17791,271390479318953639,9223372036854775808,4613638148422211863,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(257,1),(277,1),(16381,1),(17791,1)] [26161] [7,7,181,5,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr257 | exact pr277 | exact pr16381 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_16381_17791_26161

private theorem node8191_16381_26161 : Empty ⟨26161,4240552494440411,144115188075855872,72089392405486987,false⟩ := by
  apply witness_split _ [(139,1),(257,1),(277,1),(16381,1),(26161,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr257 | exact pr277 | exact pr16381 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_16381 : Empty ⟨16381,2120357294437331,72057594037927936,36046074005434627,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(257,1),(277,1),(16381,1)] [16447,17791,26161] [3,7,181,3,0,3,3,3,0,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr257 | exact pr277 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_16381_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_16381_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_16381_26161

private theorem node8191_16447_17791_26161 : Empty ⟨26161,17368331029425883579,590295810358705651712,295261627500240020843,false⟩ := by
  apply witness_split _ [(277,1),(8191,1),(16447,1),(17791,1),(26161,1)] [] [7,7,7,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr8191 | exact pr16447 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_16447_17791 : Empty ⟨17791,8684497465537249459,295147905179352825856,147636456914133240803,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(277,1),(8191,1),(16447,1),(17791,1)] [26161] [7,7,7,3,5,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr277 | exact pr8191 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_16447_17791_26161

private theorem node8191_16447_26161 : Empty ⟨26161,135697713062233591,4611686018427387904,2306861122057971047,false⟩ := by
  apply witness_split _ [(139,1),(277,1),(8191,1),(16447,1),(26161,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr8191 | exact pr16447 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_16447 : Empty ⟨16447,67851450042700111,2305843009213693952,1153474650725901887,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(277,1),(8191,1),(16447,1)] [17791,26161] [7,7,3,3,3,3,0,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr277 | exact pr8191 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_16447_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_16447_26161

private theorem node8191_17791_26161 : Empty ⟨26161,271396672618863749,9223372036854775808,4613743434520683733,false⟩ := by
  apply witness_split _ [(257,1),(277,1),(8191,1),(17791,1),(26161,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr257 | exact pr277 | exact pr8191 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191_17791 : Empty ⟨17791,135703523356422029,4611686018427387904,2306959897059174493,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(257,1),(277,1),(8191,1),(17791,1)] [26161] [7,3,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr257 | exact pr277 | exact pr8191 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_17791_26161

private theorem node8191_26161 : Empty ⟨26161,2120405682312521,72057594037927936,36046896599312857,false⟩ := by
  apply witness_split _ [(139,1),(257,1),(277,1),(8191,1),(26161,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr257 | exact pr277 | exact pr8191 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191 : Empty ⟨8191,1060243367238641,36028797018963968,18024137243056897,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(257,1),(277,1),(8191,1)] [8863,13183,16381,16447,17791,26161] [3,0,0,3,3,0,5,0,3,0,3,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr257 | exact pr277 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node8191_8863
  · rw [take_by_shift _ 13183 7 103 (by decide) (by decide)]
    exact @node8191_13183
  · rw [take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node8191_16381
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8191_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8191_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8191_26161

private theorem node8863_13183_16447_17791 : Empty ⟨17791,4341959562196100191,147573952589676412928,73813312557333703247,false⟩ := by
  apply witness_split _ [(127,1),(8863,1),(13183,1),(16447,1),(17791,1)] [] [7,7,7,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr8863 | exact pr13183 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8863_13183_16447 : Empty ⟨16447,33923465749269739,1152921504606846976,576698917737585563,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(8863,1),(13183,1),(16447,1)] [17791] [7,7,5,5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr8863 | exact pr13183 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8863_13183_16447_17791

private theorem node8863_13183_17791 : Empty ⟨17791,67847243113297121,2305843009213693952,1153403132926051057,false⟩ := by
  apply witness_split _ [(127,1),(257,1),(8863,1),(13183,1),(17791,1)] [] [7,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr257 | exact pr8863 | exact pr13183 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8863_13183 : Empty ⟨13183,530086380346709,18014398509481984,9011468465894053,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(257,1),(8863,1),(13183,1)] [16447,17791] [3,5,5,0,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr257 | exact pr8863 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8863_13183_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8863_13183_17791

private theorem node8863_16447_17791_26161 : Empty ⟨26161,67845671027416111,2305843009213693952,1153376407466073887,false⟩ := by
  apply witness_split _ [(8863,1),(16447,1),(17791,1),(26161,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr8863 | exact pr16447 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8863_16447_17791 : Empty ⟨17791,33924132208617031,1152921504606846976,576710247546489527,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(8863,1),(16447,1),(17791,1)] [26161] [3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr8863 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8863_16447_17791_26161

private theorem node8863_16447_26161 : Empty ⟨26161,530074097735419,18014398509481984,9011259661502123,false⟩ := by
  apply witness_split _ [(139,1),(8863,1),(16447,1),(26161,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr8863 | exact pr16447 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8863_16447 : Empty ⟨16447,265047179866099,9007199254740992,4505802057723683,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(8863,1),(16447,1)] [17791,26161] [5,3,0,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr8863 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8863_16447_17791
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8863_16447_26161

private theorem node8863_17791_26161 : Empty ⟨26161,1060153064634641,36028797018963968,18022602098788897,false⟩ := by
  apply witness_split _ [(257,1),(8863,1),(17791,1),(26161,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr257 | exact pr8863 | exact pr17791 | exact pr26161) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8863_17791 : Empty ⟨17791,530096794407161,18014398509481984,9011645504921737,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(257,1),(8863,1),(17791,1)] [26161] [3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr257 | exact pr8863 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 26161 1 13081 (by decide) (by decide)]
    exact @node8863_17791_26161

private theorem node8863 : Empty ⟨8863,4141613985869,140737488355328,70407437759773,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(257,1),(8863,1)] [13183,16447,17791] [3,5,0,5,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr257 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 13183 7 103 (by decide) (by decide)]
    exact @node8863_13183
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node8863_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node8863_17791

private theorem node13183_16447_17791 : Empty ⟨17791,135701545608520789,4611686018427387904,2306926275344853413,false⟩ := by
  apply witness_split _ [(127,1),(277,1),(13183,1),(16447,1),(17791,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr277 | exact pr13183 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node13183_16447 : Empty ⟨16447,1060227915214681,36028797018963968,18023874558649577,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(277,1),(13183,1),(16447,1)] [17791] [5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr277 | exact pr13183 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node13183_16447_17791

private theorem node13183_17791 : Empty ⟨17791,2120465569489259,72057594037927936,36047914681317403,false⟩ := by
  apply witness_split _ [(127,1),(257,1),(277,1),(13183,1),(17791,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr257 | exact pr277 | exact pr13183 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node13183 : Empty ⟨13183,16567068414311,562949953421312,281640163043287,false⟩ := by
  apply witness_split _ [(139,1),(127,1),(257,1),(277,1),(13183,1)] [16447,17791] [3,3,0,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr257 | exact pr277 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 16447 6 257 (by decide) (by decide)]
    exact @node13183_16447
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node13183_17791

private theorem node16447_17791 : Empty ⟨17791,1060248744419149,36028797018963968,18024228655125533,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(277,1),(16447,1),(17791,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr277 | exact pr16447 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node16447 : Empty ⟨16447,8283658899121,281474976710656,140822201285057,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(277,1),(16447,1)] [17791] [3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr277 | exact pr16447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @node16447_17791

private theorem node17791 : Empty ⟨17791,16567393890419,562949953421312,281645696137123,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(257,1),(277,1),(17791,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr257 | exact pr277 | exact pr17791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h
theorem step {R : Finset ℕ} {T : ℚ} (lo : (l:ℚ)/u ≤ T) (hi : T<2)
    (M : Model false F T (after base [127,257,277]) R) :
    ∃ q ∈ ([4111,4447] : List ℕ), Prefix R [q] := by
  have eq : after base [127,257,277] = (⟨277,129440039951,4398046511104,2200480679167,false⟩ : State) := by
    rw [state_at_stem]
    simp only [after]
    rw [take_by_shift _ 127 7 1 (by decide) (by decide), take_by_shift _ 257 1 129 (by decide) (by decide), take_by_shift _ 277 1 139 (by decide) (by decide)]
    rfl
  rw [eq] at M
  obtain ⟨p,hp,pref⟩ := cover_sound (by decide : 0<l) (by decide : 0<u) lo hi 1 1
    (paths:=[[823],[4111],[4447],[8191],[8863],[13183],[16447],[17791]]) (stock:=[(139,1),(103,1),(127,1),(257,1),(277,1)])
    (by decide +kernel) (by decide +kernel) M (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 823 3 103 (by decide) (by decide)] at child
    exact (node823 lo hi child).elim
  · exact ⟨4111,by decide,pref⟩
  · exact ⟨4447,by decide,pref⟩
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 8191 13 1 (by decide) (by decide)] at child
    exact (node8191 lo hi child).elim
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 8863 5 277 (by decide) (by decide)] at child
    exact (node8863 lo hi child).elim
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 13183 7 103 (by decide) (by decide)] at child
    exact (node13183 lo hi child).elim
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 16447 6 257 (by decide) (by decide)] at child
    exact (node16447 lo hi child).elim
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 17791 7 139 (by decide) (by decide)] at child
    exact (node17791 lo hi child).elim

#print axioms step
end Core3139HeightTwoLeaves.NextLeft
