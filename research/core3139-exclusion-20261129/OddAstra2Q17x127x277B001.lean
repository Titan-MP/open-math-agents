import OddAstra2Q17x127x277B000
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n35 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(991,1),(1663,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1575485521235539197931,9444732965739290427392,4726456563706617593793,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(991,1),(1663,1),(8863,1),(16381,1)] [17791] [3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n34 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n36 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(8191,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,100831561166405457997429,604462909807314587353088,302494683499216373992287,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(8191,1),(8863,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n37 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(991,1),(1663,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,787790849425572405241,4722366482869645213696,2363372548276717215723,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(991,1),(1663,1),(8191,1),(8863,1)] [16381,17791] [3,5,0,53,3,5,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n35 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n36 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n38 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(1663,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6302298883483359703381,37778931862957161709568,18906896650450079110143,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(1663,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n39 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(991,1),(1663,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,49239477533819740249,295147905179352825856,147718432601459220747,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(991,1),(1663,1),(16381,1)] [17791] [3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n38 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n40 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(991,1),(1663,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,24621241711709754739,147573952589676412928,73863725135129264217,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(991,1),(1663,1),(8191,1)] [8863,16381] [3,0,53,3,5,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n37 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n39 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n41 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(991,1),(1663,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,96177615605612551,576460752303423488,288532846816837653,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(991,1),(1663,1),(8863,1)] [] [53,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n42 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(991,1),(1663,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1663,3005889599769229,18014398509481984,9017668799307687,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(991,1),(1663,1)] [4447,7927,8191,8863] [23,3,0,5,3,53,7,3,0,19,3,5,5,3,0,3,17,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n23 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n33 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n40 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n41 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n43 (hp : ∀ e ∈ ([(373,1),(3301,1),(7927,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12601802423385536947609,75557863725914323419136,37805407270156610842827,false⟩ := by
  apply witness_split_prime _ [(373,1),(3301,1),(7927,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n44 (hp : ∀ e ∈ ([(373,1),(3301,1),(7927,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6301285858613694715699,37778931862957161709568,18903857575841084147097,false⟩ := by
  apply witness_split_prime _ [(373,1),(3301,1),(7927,1),(8191,1),(8863,1),(8893,1)] [16381] [3,5,5,0,83,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n43 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n45 (hp : ∀ e ∈ ([(373,1),(3301,1),(4447,1),(7927,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6301609735386875385811,37778931862957161709568,18904829206160626157433,false⟩ := by
  apply witness_split_prime _ [(373,1),(3301,1),(4447,1),(7927,1),(8863,1),(16381,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n46 (hp : ∀ e ∈ ([(373,1),(3301,1),(4447,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3150997212780287911921,18889465931478580854784,9452991638340863735763,false⟩ := by
  apply witness_split_prime _ [(373,1),(3301,1),(4447,1),(7927,1),(8191,1),(8863,1)] [8893,16381] [3,5,0,83,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n44 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n45 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n47 (hp : ∀ e ∈ ([(277,1),(373,1),(3301,1),(7927,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,393850758352453315411,2361183241434822606848,1181552275057359946233,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(3301,1),(7927,1),(8893,1),(16381,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n48 (hp : ∀ e ∈ ([(277,1),(373,1),(3301,1),(7927,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,196937400748729937521,1180591620717411303424,590812202246189812563,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(3301,1),(7927,1),(8191,1),(8893,1)] [16381] [3,5,0,83,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n47 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n49 (hp : ∀ e ∈ ([(277,1),(373,1),(3301,1),(4447,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,98479772982076018459,590295810358705651712,295439318946228055377,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(3301,1),(4447,1),(7927,1),(8191,1)] [8863,8893] [83,0,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n46 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n48 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n50 (hp : ∀ e ∈ ([(373,1),(3301,1),(7927,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,769293841852483789,4611686018427387904,2307881525557451367,false⟩ := by
  apply witness_split_prime _ [(373,1),(3301,1),(7927,1),(8863,1),(8893,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n51 (hp : ∀ e ∈ ([(373,1),(3301,1),(4447,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,384690173700438031,2305843009213693952,1154070521101314093,false⟩ := by
  apply witness_split_prime _ [(373,1),(3301,1),(4447,1),(7927,1),(8863,1)] [8893] [0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n50 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n52 (hp : ∀ e ∈ ([(277,1),(373,1),(3301,1),(7927,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,24043145006559631,144115188075855872,72129435019678893,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(3301,1),(7927,1),(8893,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n53 (hp : ∀ e ∈ ([(277,1),(373,1),(3301,1),(4447,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,12022924304978149,72057594037927936,36068772914934447,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(3301,1),(4447,1),(7927,1)] [8191,8863,8893] [0,0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n49 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n51 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n52 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n54 (hp : ∀ e ∈ ([(373,1),(991,1),(3301,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1575424019373668110897,9444732965739290427392,4726272058121004332691,false⟩ := by
  apply witness_split_prime _ [(373,1),(991,1),(3301,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n55 (hp : ∀ e ∈ ([(373,1),(991,1),(3301,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,787760096617405255867,4722366482869645213696,2363280289852215767601,false⟩ := by
  apply witness_split_prime _ [(373,1),(991,1),(3301,1),(8191,1),(8863,1),(8893,1)] [16381] [3,5,5,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n54 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n56 (hp : ∀ e ∈ ([(373,1),(991,1),(3301,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,393924339329540219593,2361183241434822606848,1181773017988620658779,false⟩ := by
  apply witness_split_prime _ [(373,1),(991,1),(3301,1),(4447,1),(8191,1),(8863,1)] [8893] [0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n55 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n57 (hp : ∀ e ∈ ([(277,1),(373,1),(991,1),(3301,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,24620280578023384393,147573952589676412928,73860841734070153179,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(991,1),(3301,1),(8191,1),(8893,1)] [] [3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n58 (hp : ∀ e ∈ ([(277,1),(373,1),(991,1),(3301,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,12311524539578318947,73786976294838206464,36934573618734956841,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(991,1),(3301,1),(4447,1),(8191,1)] [8863,8893] [0,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n56 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n57 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n59 (hp : ∀ e ∈ ([(373,1),(991,1),(3301,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,96173861142400837,576460752303423488,288521583427202511,false⟩ := by
  apply witness_split_prime _ [(373,1),(991,1),(3301,1),(8863,1),(8893,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n60 (hp : ∀ e ∈ ([(373,1),(991,1),(3301,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,48092337850023223,288230376151711744,144277013550069669,false⟩ := by
  apply witness_split_prime _ [(373,1),(991,1),(3301,1),(4447,1),(8863,1)] [8893] [0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n59 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n61 (hp : ∀ e ∈ ([(277,1),(373,1),(991,1),(3301,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3005772259556023,18014398509481984,9017316778668069,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(991,1),(3301,1),(8893,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n62 (hp : ∀ e ∈ ([(277,1),(373,1),(991,1),(3301,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,1503055126306717,9007199254740992,4509165378920151,false⟩ := by
  apply witness_split_prime _ [(277,1),(373,1),(991,1),(3301,1),(4447,1)] [7927,8191,8863,8893] [0,0,7,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n53 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n58 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n60 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n61 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n63 (hp : ∀ e ∈ ([(139,1),(373,1),(3301,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,98490805616474031877,590295810358705651712,295472416849422095631,false⟩ := by
  apply witness_split_prime _ [(139,1),(373,1),(3301,1),(7927,1),(8191,1),(8863,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n64 (hp : ∀ e ∈ ([(139,1),(277,1),(373,1),(3301,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,3078184943671816183,18446744073709551616,9234554831015448549,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(373,1),(3301,1),(7927,1),(8191,1)] [8863] [3,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n63 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n65 (hp : ∀ e ∈ ([(139,1),(373,1),(3301,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12024271226525947,72057594037927936,36072813679577841,false⟩ := by
  apply witness_split_prime _ [(139,1),(373,1),(3301,1),(7927,1),(8863,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n66 (hp : ∀ e ∈ ([(139,1),(277,1),(373,1),(3301,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,375800872136713,2251799813685248,1127402616410139,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(373,1),(3301,1),(7927,1)] [8191,8863] [0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n64 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n65 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n67 (hp : ∀ e ∈ ([(139,1),(373,1),(991,1),(3301,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12312903792850481341,73786976294838206464,36938711378551444023,false⟩ := by
  apply witness_split_prime _ [(139,1),(373,1),(991,1),(3301,1),(8191,1),(8863,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n68 (hp : ∀ e ∈ ([(139,1),(277,1),(373,1),(991,1),(3301,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,384821657522236639,2305843009213693952,1154464972566709917,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(373,1),(991,1),(3301,1),(8191,1)] [8863] [5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n67 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n69 (hp : ∀ e ∈ ([(139,1),(373,1),(991,1),(3301,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1503223512739651,9007199254740992,4509670538218953,false⟩ := by
  apply witness_split_prime _ [(139,1),(373,1),(991,1),(3301,1),(8863,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
