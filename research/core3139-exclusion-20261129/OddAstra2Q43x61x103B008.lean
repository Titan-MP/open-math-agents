import OddAstra2Q43x61x103B007
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n560 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,25241262300504976185067,151115727451828646838272,75723786901514928555201,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1),(5503,1)] [8191,8863,8893] [0,0,29,3,11,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n556 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n558 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n559 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n561 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(383,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,103371086667872807235931777,618970019642690137449562112,310113260003618421707795331,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(383,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n562 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(383,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,51691355269541254219969483,309485009821345068724781056,155074065808623762659908449,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(383,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n561 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n563 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3230710933882519192638283,19342813113834066795298816,9692132801647557577914849,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(8191,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n564 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,1615537110421181024363257,9671406556917033397649408,4846611331263543073089771,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n562 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n563 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n565 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,197233196242361253127,1180591620717411303424,591699588727083759381,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1)] [5503,8191] [0,29,3,11,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n560 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n564 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n566 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(383,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,206774341723511996873650891,1237940039285380274899124224,620323025170535990620952673,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(383,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n567 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6462427243305068614916089,38685626227668133590597632,19387281729915205844748267,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1),(8191,1)] [8863] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n566 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n568 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,788966822525341059079,4722366482869645213696,2366900467576023177237,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1)] [8191] [0,29,3,11,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n567 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n569 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,6164923381535465299,36893488147419103232,18494770144606395897,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(383,1),(487,1),(823,1)] [1531,4447,5503] [3,23,3,5,3,29,7,3,5,0,3,11,3,5,3,3,5,3,5,3,17,5,3,0,11,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n552 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n565 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n568 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n570 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(5503,1),(6121,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,26460078847103857813729279019,158456325028528675187087900672,79380236541311573441187837057,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(5503,1),(6121,1),(8191,1),(8863,1),(8893,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n571 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(4447,1),(5503,1),(6121,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,13231527114929816225981570201,79228162514264337593543950336,39694581344789448677944710603,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(4447,1),(5503,1),(6121,1),(8191,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n570 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n572 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(5503,1),(6121,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,826970759409654588108203801,4951760157141521099596496896,2480912278228963764324611403,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(5503,1),(6121,1),(8191,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n573 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(5503,1),(6121,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,413531875305828624009578579,2475880078570760549798248448,1240595625917485872028735737,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(5503,1),(6121,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n571 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n572 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n574 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(5503,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,50486128104728192407469,302231454903657293676544,151458384314184577222407,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(5503,1),(6121,1)] [8191] [0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n573 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n575 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(3061,1),(5503,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,13232200841526696416896801679,79228162514264337593543950336,39696602524580089250690405037,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(3061,1),(5503,1),(8191,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n576 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(3061,1),(4447,1),(5503,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6616844387975848303827738341,39614081257132168796771975168,19850533163927544911483215023,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(3061,1),(4447,1),(5503,1),(8191,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n575 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n577 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(5503,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,413552931637469807907075941,2475880078570760549798248448,1240658794912409423721227823,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(5503,1),(8191,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n578 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(4447,1),(5503,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,206799717417275186749439639,1237940039285380274899124224,620399152251825560248318917,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(4447,1),(5503,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n576 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n577 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n579 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,25247188062174970913129,151115727451828646838272,75741564186524912739387,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(4447,1),(5503,1)] [6121,8191] [0,0,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n574 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n578 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n580 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,394494549973344043889,2361183241434822606848,1183483649920032131667,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(6121,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n581 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,197279499668094448349,1180591620717411303424,591838499004283345047,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(4447,1)] [5503,6121] [0,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n579 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n580 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n582 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(5503,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,1578046279864452157553,9444732965739290427392,4734138839593356472659,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(5503,1),(6121,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n583 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,789152044219096234973,4722366482869645213696,2367456132657288704919,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1),(5503,1)] [6121] [0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n582 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n584 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,12330726882458921093,73786976294838206464,36992180647376763279,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(6121,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n585 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,6166370688973494113,36893488147419103232,18499112066920482339,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(3061,1)] [4447,5503,6121] [3,0,5,3,3,17,5,3,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n581 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n583 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n584 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n586 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,12627718040898360165959,75557863725914323419136,37883154122695080497877,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1),(4447,1),(5503,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n587 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,98671974515469650579,590295810358705651712,296015923546408951737,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1),(4447,1)] [5503] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n586 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n588 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,394704926396418273683,2361183241434822606848,1184114779189254821049,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1),(5503,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n589 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,3084192592230780623,18446744073709551616,9252577776692341869,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1531,1)] [3061,4447,5503] [23,3,0,3,3,5,5,3,5,3,3,17,3,5,3,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n585 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n587 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n588 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n590 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(383,1),(487,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,3158991515130027396187,18889465931478580854784,9476974545390082188561,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(383,1),(487,1),(4447,1),(5503,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n591 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(191,1),(277,1),(383,1),(487,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,24684105969578625847,147573952589676412928,74052317908735877541,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(191,1),(277,1),(383,1),(487,1),(4447,1)] [5503] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n590 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n592 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,771551771929711939,4611686018427387904,2314655315789135817,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(383,1),(487,1)] [823,1531,4447] [7,3,23,3,7,3,5,3,0,3,7,3,5,3,7,3,5,3,5,3,17,0,3,5,3,5,3,3,11,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n569 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n589 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n591 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n593 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(1951,1),(4447,1),(5503,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,1616080476312338886534917,9671406556917033397649408,4848241428937016659604751,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(1951,1),(4447,1),(5503,1),(6121,1)] [] [29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n594 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,808172249304373359203297,4835703278458516698824704,2424516747913120077609891,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1),(4447,1),(5503,1)] [6121] [0,29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n593 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n595 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(4447,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,12627923038602684375977,75557863725914323419136,37883769115808053127931,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(4447,1),(6121,1)] [] [29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n596 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,6314993043810295192757,37778931862957161709568,18944979131430885578271,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1),(4447,1)] [5503,6121] [0,29,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n594 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n595 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n597 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(5503,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,50513871420601552783529,302231454903657293676544,151541614261804658350587,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(5503,1),(6121,1)] [] [29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n598 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,25261061986352124337589,151115727451828646838272,75783185959056373012767,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1),(5503,1)] [6121] [0,29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n597 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n599 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,394711334015240190749,2361183241434822606848,1184134002045720572247,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(6121,1)] [] [29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n600 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,197387909397263555609,1180591620717411303424,592163728191790666827,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(3061,1)] [4447,5503,6121] [3,0,47,3,3,3,17,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n596 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n598 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n599 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n601 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,404218135800390595537487,2417851639229258349412352,1212654407401171786612461,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1),(4447,1),(5503,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n602 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3158528046414100601147,18889465931478580854784,9475584139242301803441,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1),(4447,1)] [5503] [3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n601 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n603 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,12634657269227410114619,75557863725914323419136,37903971807682230343857,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1),(5503,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n604 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,98726197088275238039,590295810358705651712,296178591264825714117,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(1951,1)] [3061,4447,5503] [23,3,47,0,3,5,3,5,3,17,3,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n600 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n602 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n603 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n605 (hp : ∀ e ∈ ([(61,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,50528400335752266570287,302231454903657293676544,151585201007256799710861,false⟩ := by
  apply witness_split_prime _ [(61,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n606 (hp : ∀ e ∈ ([(61,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,25268327630736429990467,151115727451828646838272,75804982892209289971401,false⟩ := by
  apply witness_split_prime _ [(61,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1)] [6121] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n605 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n607 (hp : ∀ e ∈ ([(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,197444682558907230527,1180591620717411303424,592334047676721691581,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1)] [5503] [0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n606 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n608 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,6171533815086149099,36893488147419103232,18514601445258447297,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(3061,1)] [4447] [3,3,3,17,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n607 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n609 (hp : ∀ e ∈ ([(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,98754592942726876817,590295810358705651712,296263778828180630451,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1531,1),(4447,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n610 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,3086774998659553829,18446744073709551616,9260324995978661487,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1531,1)] [1951,3061,4447] [23,3,0,5,3,5,3,5,3,17,0,3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n604 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n608 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n609 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n611 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(383,1),(823,1),(1951,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,790147773858001652671,4722366482869645213696,2370443321574004958013,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(383,1),(823,1),(1951,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n612 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(383,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,24697670466890539627,147573952589676412928,74093011400671618881,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(383,1),(823,1),(1951,1)] [4447] [23,3,47,3,3,5,3,5,3,17,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n611 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n613 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,772197795223128097,4611686018427387904,2316593385669384291,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(383,1),(823,1)] [1531,1951] [3,23,3,5,3,0,3,3,5,3,5,5,3,17,3,0,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n610 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n612 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n614 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(3061,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,790333272797643262277,4722366482869645213696,2370999818392929786831,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(3061,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n615 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,24703468612294223849,147573952589676412928,74110405836882671547,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(3061,1)] [4447] [3,47,3,17,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n614 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n616 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,12355769501934811079,73786976294838206464,37067308505804433237,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(1531,1),(1951,1)] [3061] [23,3,47,0,5,5,3,17,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n615 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n617 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,772379080138363739,4611686018427387904,2317137240415091217,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(3061,1)] [] [3,17,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n618 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,386315704571001269,2305843009213693952,1158947113713003807,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(1531,1)] [1951,3061] [23,0,5,5,3,3,5,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n616 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n617 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n619 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(383,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,3090959973377552347,18446744073709551616,9272879920132657041,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(383,1),(1951,1)] [] [23,3,5,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n620 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,96642008393660017,576460752303423488,289926025180980051,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(383,1)] [487,823,1531,1951] [7,3,23,3,0,3,7,3,5,7,3,5,3,5,3,3,0,3,5,0,3,0,3,5,3,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n592 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n613 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n618 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n619 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n621 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(2467,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2467,48250100670501137,288230376151711744,144750302011503411,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(2467,1)] [] [3,5,5,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n622 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,12067414719780787,72057594037927936,36202244159342361,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(617,1)] [2467] [3,23,3,0,7,3,3,5,7,3,5,5,3,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2467 2 617 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n621 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n623 (hp : ∀ e ∈ ([(43,1),(191,1),(277,1),(487,1),(761,1),(823,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3085760209297442767,18446744073709551616,9257280627892328301,false⟩ := by
  apply witness_split_prime _ [(43,1),(191,1),(277,1),(487,1),(761,1),(823,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n624 (hp : ∀ e ∈ ([(139,1),(43,1),(191,1),(277,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,96451690823553979,576460752303423488,289355072470661937,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(191,1),(277,1),(487,1),(761,1),(823,1)] [4447] [3,23,3,5,3,3,17,7,3,5,3,5,3,3,5,5,3,11,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n623 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n625 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(191,1),(277,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,12071110759205419,72057594037927936,36213332277616257,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(191,1),(277,1),(487,1),(761,1)] [823] [3,23,3,17,7,3,3,5,7,3,5,0,3,5,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n624 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n626 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,385939401685777201,2305843009213693952,1157818205057331603,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1031,1)] [] [23,3,3,7,5,3,3,5,3,5,3,5,3,17,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n627 (hp : ∀ e ∈ ([(139,1),(43,1),(191,1),(277,1),(487,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,193030124999044297,1152921504606846976,579090374997132891,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(191,1),(277,1),(487,1),(823,1),(1523,1)] [] [23,3,5,3,3,5,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n628 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,193041066871153909,1152921504606846976,579123200613461727,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1667,1)] [] [23,3,3,3,5,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n629 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,772253138387738473,4611686018427387904,2316759415163215419,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(2063,1)] [] [3,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
