import OddAstra2Q17x127x277B003
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n140 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(3967,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,24631794014103087169,147573952589676412928,73895382042309261507,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(3967,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n141 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(3967,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12317281904949559051,73786976294838206464,36951845714848677153,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(3967,1),(4447,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n140 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n142 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(3967,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,769830412039552651,4611686018427387904,2309491236118657953,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(3967,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n143 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,384958488962092729,2305843009213693952,1154875466886278187,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(3967,1),(4447,1)] [7933,8191,8863,8893] [0,0,0,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n135 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n139 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n141 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n142 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n144 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(1663,1),(7933,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6306301522192801100683,37778931862957161709568,18918904566578403302049,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(1663,1),(7933,1),(8191,1),(8863,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n145 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(1663,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,197094157920275968057,1180591620717411303424,591282473760827904171,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(1663,1),(7933,1),(8191,1)] [8863] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n144 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n146 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(1663,1),(7933,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,769906180221316213,4611686018427387904,2309718540663948639,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(1663,1),(7933,1),(8863,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n147 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(1663,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,24062282739625927,144115188075855872,72186848218877781,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(1663,1),(7933,1)] [8191,8863] [0,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n145 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n146 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n148 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(1663,1),(3967,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3153548233775222736217,18889465931478580854784,9460644701325668208651,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(1663,1),(3967,1),(8191,1),(8863,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n149 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(1663,1),(3967,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,98559501382797777043,590295810358705651712,295678504148393331129,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(1663,1),(3967,1),(8191,1)] [8863] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n148 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n150 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(1663,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,12032657963960173,72057594037927936,36097973891880519,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(1663,1),(3967,1)] [4447,7933,8191] [3,0,0,3,3,3,17,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n143 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n147 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n149 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n151 (hp : ∀ e ∈ ([(277,1),(373,1),(1663,1),(4447,1),(7873,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7873,6015728547125113,36028797018963968,18047185641375339,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(1663,1),(4447,1),(7873,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n152 (hp : ∀ e ∈ ([(31,1),(127,1),(373,1),(1663,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1576639719650887319647,9444732965739290427392,4729919158952661958941,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(373,1),(1663,1),(8191,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n153 (hp : ∀ e ∈ ([(31,1),(127,1),(373,1),(1663,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,788408504811368032213,4722366482869645213696,2365225514434104096639,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(373,1),(1663,1),(4447,1),(8191,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n152 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n154 (hp : ∀ e ∈ ([(31,1),(127,1),(277,1),(373,1),(1663,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,49275550303880829013,295147905179352825856,147826650911642487039,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(277,1),(373,1),(1663,1),(8191,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n155 (hp : ∀ e ∈ ([(31,1),(127,1),(277,1),(373,1),(1663,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,24640545620303389927,147573952589676412928,73921636860910169781,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(277,1),(373,1),(1663,1),(4447,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n153 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n154 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n156 (hp : ∀ e ∈ ([(31,1),(127,1),(277,1),(373,1),(1663,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3008246321609497,18014398509481984,9024738964828491,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(277,1),(373,1),(1663,1),(4447,1)] [7873,8191] [0,3,3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 7873 1 3937 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n151 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n155 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n157 (hp : ∀ e ∈ ([(31,1),(139,1),(127,1),(277,1),(373,1),(1663,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1663,94028837126989,562949953421312,282086511380967,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(127,1),(277,1),(373,1),(1663,1)] [3967,4447] [23,3,5,3,19,3,5,3,3,17,3,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n150 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n156 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n158 (hp : ∀ e ∈ ([(277,1),(373,1),(3301,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,6016770621653629,36028797018963968,18050311864960887,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(3301,1),(3967,1),(4447,1)] [] [7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n159 (hp : ∀ e ∈ ([(139,1),(277,1),(373,1),(3301,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,188066363033473,1125899906842624,564199089100419,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(373,1),(3301,1),(3967,1)] [4447] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n158 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n160 (hp : ∀ e ∈ ([(31,1),(277,1),(373,1),(3301,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,47017869743197,281474976710656,141053609229591,false⟩ := by
  apply witness_split_prime _ [(31,1),(277,1),(373,1),(3301,1),(4447,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n161 (hp : ∀ e ∈ ([(31,1),(139,1),(277,1),(373,1),(3301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3301,1469638833889,8796093022208,4408916501667,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(277,1),(373,1),(3301,1)] [3967,4447] [3,3,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n159 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n160 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n162 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(3613,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,188071281526357,1125899906842624,564213844579071,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(3613,1),(3967,1)] [] [3,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n163 (hp : ∀ e ∈ ([(31,1),(127,1),(277,1),(373,1),(3613,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3613,1469677269301,8796093022208,4409031807903,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(277,1),(373,1),(3613,1)] [3967] [3,3,17,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n162 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n164 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3009296666570779,18014398509481984,9027889999712337,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(3967,1),(4447,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n165 (hp : ∀ e ∈ ([(139,1),(13,1),(127,1),(277,1),(373,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,94061667788023,562949953421312,282185003364069,false⟩ := by
  apply witness_split_prime _ [(139,1),(13,1),(127,1),(277,1),(373,1),(3967,1)] [4447] [3,3,3,17,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n164 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n166 (hp : ∀ e ∈ ([(31,1),(13,1),(127,1),(277,1),(373,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,23516056633147,140737488355328,70548169899441,false⟩ := by
  apply witness_split_prime _ [(31,1),(13,1),(127,1),(277,1),(373,1),(4447,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n167 (hp : ∀ e ∈ ([(31,1),(139,1),(13,1),(127,1),(277,1),(373,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨373,735042022039,4398046511104,2205126066117,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(13,1),(127,1),(277,1),(373,1)] [991,1663,3301,3613,3967,4447] [7,3,23,3,5,3,19,7,3,5,3,3,5,3,17,5,3,0,3,0,3,11,3,0,0,3,0,3,0,5,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 991 5 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n127 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1663 7 13 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n157 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3301 1 1651 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n161 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3613 1 1807 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n163 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n165 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n166 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n168 (hp : ∀ e ∈ ([(127,1),(1087,1),(7927,1),(8863,1),(8893,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12904020158274209910722461,77371252455336267181195264,38712060474822629732167383,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(7927,1),(8863,1),(8893,1),(9133,1),(16381,1)] [] [3,5,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n169 (hp : ∀ e ∈ ([(127,1),(1087,1),(7927,1),(8191,1),(8863,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,6452403950700448896815071,38685626227668133590597632,19357211852101346690445213,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(7927,1),(8191,1),(8863,1),(8893,1),(9133,1)] [16381] [3,5,5,5,0,83,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n168 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n170 (hp : ∀ e ∈ ([(127,1),(1087,1),(4567,1),(7927,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6452716529381179969590439,38685626227668133590597632,19358149588143539908771317,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4567,1),(7927,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n171 (hp : ∀ e ∈ ([(127,1),(1087,1),(4567,1),(7927,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3226555222035360791826829,19342813113834066795298816,9679665666106082375480487,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4567,1),(7927,1),(8191,1),(8863,1),(8893,1)] [9133,16381] [3,5,5,0,83,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n169 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n170 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n172 (hp : ∀ e ∈ ([(127,1),(1087,1),(4447,1),(7927,1),(8863,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6452735594720050767230719,38685626227668133590597632,19358206784160152301692157,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4447,1),(7927,1),(8863,1),(9133,1),(16381,1)] [] [3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n173 (hp : ∀ e ∈ ([(127,1),(1087,1),(4447,1),(7927,1),(8191,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,3226564755286730714509909,19342813113834066795298816,9679694265860192143529727,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4447,1),(7927,1),(8191,1),(8863,1),(9133,1)] [16381] [3,5,5,0,83,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n172 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n174 (hp : ∀ e ∈ ([(127,1),(1087,1),(4447,1),(4567,1),(7927,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3226721062201518871558381,19342813113834066795298816,9680163186604556614675143,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4447,1),(4567,1),(7927,1),(8863,1),(16381,1)] [] [3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
