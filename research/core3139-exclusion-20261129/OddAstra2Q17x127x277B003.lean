import OddAstra2Q17x127x277B002
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n105 (hp : ∀ e ∈ ([(127,1),(991,1),(8863,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,96193076028003811,576460752303423488,288579228084011433,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(8863,1),(8893,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n106 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(991,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,48101497953984787,288230376151711744,144304493861954361,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(991,1),(8863,1),(8893,1)] [9697] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n105 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n107 (hp : ∀ e ∈ ([(127,1),(991,1),(4447,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,48101946373162369,288230376151711744,144305839119487107,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(4447,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n108 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(991,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,24053453435440273,144115188075855872,72160360306320819,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(991,1),(4447,1),(8863,1)] [8893,9697] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n106 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n107 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n109 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,3006372792480769,18014398509481984,9019118377442307,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(8893,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n110 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(991,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1503341411853073,9007199254740992,4510024235559219,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(991,1),(8893,1)] [9697] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n109 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n111 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(4447,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,1503355426533451,9007199254740992,4510066279600353,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(4447,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n112 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(991,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,751755229788667,4503599627370496,2255265689366001,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(991,1),(4447,1)] [7927,8191,8863,8893,9697] [0,0,0,3,0,3,5,0,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n96 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n104 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n108 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n110 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n111 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n113 (hp : ∀ e ∈ ([(139,1),(127,1),(7927,1),(8191,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,98510483411878992931,590295810358705651712,295531450235636978793,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(7927,1),(8191,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n114 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(373,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,49260321136867199827,295147905179352825856,147780963410601599481,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(373,1),(7927,1),(8191,1),(8863,1)] [9697] [5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n113 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n115 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(7927,1),(8191,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,3078799944160045249,18446744073709551616,9236399832480135747,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(7927,1),(8191,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n116 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(277,1),(373,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,1539558722206049233,9223372036854775808,4618676166618147699,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(277,1),(373,1),(7927,1),(8191,1)] [8863,9697] [0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n114 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n115 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n117 (hp : ∀ e ∈ ([(139,1),(127,1),(7927,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,12026673594418141,72057594037927936,36080020783254423,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(7927,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n118 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(373,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6013956920628397,36028797018963968,18041870761885191,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(373,1),(7927,1),(8863,1)] [9697] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n117 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n119 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(7927,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,375875954603839,2251799813685248,1127627863811517,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(7927,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n120 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(277,1),(373,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,187957358345263,1125899906842624,563872075035789,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(277,1),(373,1),(7927,1)] [8191,8863,9697] [0,0,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n116 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n118 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n119 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n121 (hp : ∀ e ∈ ([(139,1),(127,1),(991,1),(8191,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,12315363827573114923,73786976294838206464,36946091482719344769,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(991,1),(8191,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n122 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(373,1),(991,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6158316922749513691,36893488147419103232,18474950768248541073,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(373,1),(991,1),(8191,1),(8863,1)] [9697] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n121 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n123 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(991,1),(8191,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,384898542281141017,2305843009213693952,1154695626843423051,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(991,1),(8191,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n124 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(277,1),(373,1),(991,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,192469117409637289,1152921504606846976,577407352228911867,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(277,1),(373,1),(991,1),(8191,1)] [8863,9697] [0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n122 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n123 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n125 (hp : ∀ e ∈ ([(139,1),(127,1),(991,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,1503523846608853,9007199254740992,4510571539826559,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(991,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n126 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(373,1),(991,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,751839448510501,4503599627370496,2255518345531503,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(373,1),(991,1),(8863,1)] [9697] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n125 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n127 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(277,1),(373,1),(991,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨991,23497633672279,140737488355328,70492901016837,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(277,1),(373,1),(991,1)] [1663,3301,3613,4447,7927,8191,8863] [3,23,3,0,7,3,0,3,19,3,3,5,3,0,5,3,17,3,0,3,5,19,0,3,11,3,0,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1663 7 13 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n42 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3301 1 1651 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n70 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3613 1 1807 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n78 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n112 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n120 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n124 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n126 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n128 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(7933,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,403467190193241584089021,2417851639229258349412352,1210401570579724752267063,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(7933,1),(8191,1),(8863,1),(8893,1)] [] [53,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n129 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(4447,1),(7933,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,201756279634470406436959,1208925819614629174706176,605268838903411219310877,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(4447,1),(7933,1),(8191,1),(8863,1)] [8893] [0,53,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n128 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n130 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(7933,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12609772276151181179359,75557863725914323419136,37829316828453543538077,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(7933,1),(8191,1),(8893,1)] [] [53,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n131 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(4447,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6305595109866670719061,37778931862957161709568,18916785329600012157183,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(4447,1),(7933,1),(8191,1)] [8863,8893] [0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n129 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n130 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n132 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(7933,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,49257378854015576131,295147905179352825856,147772136562046728393,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(7933,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n133 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(4447,1),(7933,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,24631458873699231649,147573952589676412928,73894376621097694947,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(4447,1),(7933,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n132 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n134 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(7933,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1539466765492758049,9223372036854775808,4618400296478274147,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(7933,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n135 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(4447,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,769819937720262571,4611686018427387904,2309459813160787713,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(4447,1),(7933,1)] [8191,8863,8893] [0,0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n131 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n133 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n134 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n136 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(3967,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,201759024769518387001279,1208925819614629174706176,605277074308555161003837,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(3967,1),(8191,1),(8863,1),(8893,1)] [] [53,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n137 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(3967,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,100890856083441838186741,604462909807314587353088,302672568250325514560223,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(3967,1),(4447,1),(8191,1),(8863,1)] [8893] [0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n136 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n138 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(3967,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6305680905015975764341,37778931862957161709568,18917042715047927293023,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(3967,1),(8191,1),(8893,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n139 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(3967,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,3153194983088501543239,18889465931478580854784,9459584949265504629717,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(3967,1),(4447,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n137 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n138 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
