import OddAstra2Q17x127x277B001
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n70 (hp : ∀ e ∈ ([(139,1),(277,1),(373,1),(991,1),(3301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3301,46981034980129,281474976710656,140943104940387,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(373,1),(991,1),(3301,1)] [4447,7927,8191,8863] [3,0,7,3,0,3,3,0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n62 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n66 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n68 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n69 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n71 (hp : ∀ e ∈ ([(127,1),(373,1),(3613,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,98493381443000106793,590295810358705651712,295480144329000320379,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(3613,1),(7927,1),(8191,1),(8863,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n72 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(3613,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,3078265447332847747,18446744073709551616,9234796341998543241,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(3613,1),(7927,1),(8191,1)] [8863] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n71 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n73 (hp : ∀ e ∈ ([(127,1),(373,1),(3613,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12024585696862423,72057594037927936,36073757090587269,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(3613,1),(7927,1),(8863,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n74 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(3613,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,375810700443517,2251799813685248,1127432101330551,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(3613,1),(7927,1)] [8191,8863] [0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n72 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n73 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n75 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(3613,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12313225811784168769,73786976294838206464,36939677435352506307,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(3613,1),(8191,1),(8863,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n76 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(3613,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,384831721749319051,2305843009213693952,1154495165247957153,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(3613,1),(8191,1)] [8863] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n75 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n77 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(3613,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1503262826490559,9007199254740992,4509788479471677,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(3613,1),(8863,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n78 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(3613,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3613,46982263673461,281474976710656,140946791020383,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(3613,1)] [7927,8191,8863] [3,0,5,3,0,3,3,0,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n74 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n76 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n77 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n79 (hp : ∀ e ∈ ([(127,1),(7927,1),(8863,1),(8893,1),(9697,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12604320178096436026927,75557863725914323419136,37812960534289308080781,false⟩ := by
  apply witness_split_prime _ [(127,1),(7927,1),(8863,1),(8893,1),(9697,1),(16381,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n80 (hp : ∀ e ∈ ([(127,1),(7927,1),(8191,1),(8863,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,6302544812818991972197,37778931862957161709568,18907634438456975916591,false⟩ := by
  apply witness_split_prime _ [(127,1),(7927,1),(8191,1),(8863,1),(8893,1),(9697,1)] [16381] [3,0,83,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n79 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n81 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(7927,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6302809997276437897759,37778931862957161709568,18908429991829313693277,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(7927,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n82 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(7927,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3151597380360863367349,18889465931478580854784,9454792141082590102047,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(7927,1),(8191,1),(8863,1),(8893,1)] [9697,16381] [3,0,83,5,5,3,0,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n80 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n81 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n83 (hp : ∀ e ∈ ([(127,1),(4447,1),(7927,1),(8191,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,3151626760666373248663,18889465931478580854784,9454880281999119745989,false⟩ := by
  apply witness_split_prime _ [(127,1),(4447,1),(7927,1),(8191,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n84 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(4447,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1575975885580204587271,9444732965739290427392,4727927656740613761813,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(4447,1),(7927,1),(8191,1),(8863,1)] [8893,9697] [0,5,3,0,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n82 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n83 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n85 (hp : ∀ e ∈ ([(127,1),(277,1),(7927,1),(8191,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,196976747506584765463,1180591620717411303424,590930242519754296389,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(7927,1),(8191,1),(8893,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n86 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(7927,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,98498530335096372871,590295810358705651712,295495591005289118613,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(7927,1),(8191,1),(8893,1)] [9697] [5,3,0,3,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n85 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n87 (hp : ∀ e ∈ ([(127,1),(277,1),(4447,1),(7927,1),(8191,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,98499448573235404477,590295810358705651712,295498345719706213431,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(4447,1),(7927,1),(8191,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n88 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(4447,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,49254803148563316109,295147905179352825856,147764409445689948327,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(4447,1),(7927,1),(8191,1)] [8863,8893,9697] [0,5,0,3,0,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n84 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n86 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n87 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n89 (hp : ∀ e ∈ ([(127,1),(7927,1),(8863,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,769447541547917467,4611686018427387904,2308342624643752401,false⟩ := by
  apply witness_split_prime _ [(127,1),(7927,1),(8863,1),(8893,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n90 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(7927,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,384763445288836939,2305843009213693952,1154290335866510817,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(7927,1),(8863,1),(8893,1)] [9697] [5,3,0,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n89 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n91 (hp : ∀ e ∈ ([(127,1),(4447,1),(7927,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,384767032189765993,2305843009213693952,1154301096569297979,false⟩ := by
  apply witness_split_prime _ [(127,1),(4447,1),(7927,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n92 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(4447,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,192403355582981881,1152921504606846976,577210066748945643,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(4447,1),(7927,1),(8863,1)] [8893,9697] [0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n90 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n91 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n93 (hp : ∀ e ∈ ([(127,1),(277,1),(7927,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,24047948663970793,144115188075855872,72143845991912379,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(7927,1),(8893,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n94 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(7927,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12025214300463481,72057594037927936,36075642901390443,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(7927,1),(8893,1)] [9697] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n93 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n95 (hp : ∀ e ∈ ([(127,1),(277,1),(4447,1),(7927,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,12025326403764547,72057594037927936,36075979211293641,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(4447,1),(7927,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n96 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(4447,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,6013283255837299,36028797018963968,18039849767511897,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(4447,1),(7927,1)] [8191,8863,8893,9697] [0,0,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n88 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n92 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n94 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n95 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n97 (hp : ∀ e ∈ ([(127,1),(991,1),(8191,1),(8863,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,787917485745379215901,4722366482869645213696,2363752457236137647703,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(8191,1),(8863,1),(8893,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n98 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(991,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,393999369741089390317,2361183241434822606848,1181998109223268170951,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(991,1),(8191,1),(8863,1),(8893,1)] [9697] [5,3,0,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n97 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n99 (hp : ∀ e ∈ ([(127,1),(991,1),(4447,1),(8191,1),(8863,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,394003042742572964479,2361183241434822606848,1182009128227718893437,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(4447,1),(8191,1),(8863,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n100 (hp : ∀ e ∈ ([(13,1),(127,1),(373,1),(991,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,197021837089691276143,1180591620717411303424,591065511269073828429,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(373,1),(991,1),(4447,1),(8191,1),(8863,1)] [8893,9697] [0,5,3,0,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n98 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n99 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n101 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(8191,1),(8893,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,24625199543209978879,147573952589676412928,73875598629629936637,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(8191,1),(8893,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n102 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(991,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12313869504488520943,73786976294838206464,36941608513465562829,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(991,1),(8191,1),(8893,1)] [9697] [5,3,0,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n101 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n103 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(4447,1),(8191,1),(9697,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9697,12313984298735497141,73786976294838206464,36941952896206491423,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(4447,1),(8191,1),(9697,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n104 (hp : ∀ e ∈ ([(13,1),(127,1),(277,1),(373,1),(991,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6157627087198971397,36893488147419103232,18472881261596914191,false⟩ := by
  apply witness_split_prime _ [(13,1),(127,1),(277,1),(373,1),(991,1),(4447,1),(8191,1)] [8863,8893,9697] [0,5,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n100 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n102 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9697 1 4849 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n103 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
