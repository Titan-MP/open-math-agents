import OddAstra2Q17x67x1663B007
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n280 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(7933,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,196879589081078297801,1180591620717411303424,590638767243234893403,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(7933,1),(8893,1),(16381,1)] [17791] [3,5,3,3,3,3,0,5,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n279 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n281 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(7933,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12600354659735169404759,75557863725914323419136,37801063979205508214277,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(7933,1),(8191,1),(8893,1),(17791,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n282 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(7933,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,98445803929132063811,590295810358705651712,295337411787396191433,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(7933,1),(8191,1),(8893,1)] [16381,17791] [3,5,0,5,53,3,3,7,3,13,3,3,0,5,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n280 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n281 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n283 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(4447,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12601002299328054796151,75557863725914323419136,37803006897984164388453,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(4447,1),(7933,1),(16381,1),(17791,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n284 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(4447,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,98450863897847204579,590295810358705651712,295352591693541613737,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(4447,1),(7933,1),(16381,1)] [17791] [3,3,3,3,3,0,5,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n283 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n285 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(4447,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6300885772162633345661,37778931862957161709568,18902657316487900036983,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(4447,1),(7933,1),(8191,1),(17791,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n286 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(4447,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,49228436981091902369,295147905179352825856,147685310943275707107,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(4447,1),(7933,1),(8191,1)] [8893,16381,17791] [3,0,5,0,3,53,5,3,7,3,13,3,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n282 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n284 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n285 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n287 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(7933,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1538317013763297449,9223372036854775808,4614951041289892347,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(7933,1),(8893,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n288 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(7933,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12018777185829821,72057594037927936,36056331557489463,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(7933,1),(8893,1)] [17791] [3,5,5,53,3,7,13,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n287 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n289 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(4447,1),(7933,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,769244997211895171,4611686018427387904,2307734991635685513,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(4447,1),(7933,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n290 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(4447,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,6010064336600159,36028797018963968,18030193009800477,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(4447,1),(7933,1)] [8191,8893,17791] [0,3,5,0,3,53,5,3,7,13,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n286 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n288 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n289 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n291 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(3967,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12601173751007845084631,75557863725914323419136,37803521253023535253893,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(3967,1),(8893,1),(16381,1),(17791,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n292 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(3967,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,98452203439384546499,590295810358705651712,295356610318153639497,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(3967,1),(8893,1),(16381,1)] [17791] [3,5,3,3,3,0,5,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n291 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n293 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(3967,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6300971503235776758941,37778931862957161709568,18902914509707330276823,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(3967,1),(8191,1),(8893,1),(17791,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n294 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(3967,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,49229106792747623489,295147905179352825856,147687320378242870467,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(3967,1),(8191,1),(8893,1)] [16381,17791] [3,5,0,3,53,3,7,3,13,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n292 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n293 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n295 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(3967,1),(4447,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6301295363851555953149,37778931862957161709568,18903886091554667859447,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(3967,1),(4447,1),(16381,1),(17791,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n296 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(3967,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,49231637096024185121,295147905179352825856,147694911288072555363,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(3967,1),(4447,1),(16381,1)] [17791] [3,3,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n295 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n297 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(3967,1),(4447,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3150840017417013296639,18889465931478580854784,9452520052251039889917,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(3967,1),(4447,1),(8191,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n298 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(3967,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,24617321253496984331,147573952589676412928,73851963760490952993,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(3967,1),(4447,1),(8191,1)] [8893,16381,17791] [3,0,0,3,3,53,5,3,7,13,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n294 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n296 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n297 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n299 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(3967,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,769255463708433251,4611686018427387904,2307766391125299753,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(3967,1),(8893,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n300 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(3967,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6010146110700479,36028797018963968,18030438332101437,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(3967,1),(8893,1)] [17791] [3,5,3,53,3,7,13,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n299 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n301 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3005410969783541,18014398509481984,9016232909350623,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(3967,1),(4447,1)] [7933,8191,8893] [0,0,0,3,3,53,5,3,7,3,13,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n290 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n298 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n300 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n302 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,393869871735237152387,2361183241434822606848,1181609615205711457161,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(7933,1),(16381,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n303 (hp : ∀ e ∈ ([(139,2),(11,1),(67,1),(1663,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3077281331639478623,18446744073709551616,9231843994918435869,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(67,1),(1663,1),(7933,1),(16381,1)] [17791] [3,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n302 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n304 (hp : ∀ e ∈ ([(139,1),(11,1),(67,1),(1663,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,196946958023522832257,1180591620717411303424,590840874070568496771,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(67,1),(1663,1),(7933,1),(8191,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n305 (hp : ∀ e ∈ ([(139,2),(11,1),(67,1),(1663,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,1538734594191988853,9223372036854775808,4616203782575966559,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(67,1),(1663,1),(7933,1),(8191,1)] [16381,17791] [3,0,5,53,5,3,7,13,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n303 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n304 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n306 (hp : ∀ e ∈ ([(139,2),(11,1),(67,1),(1663,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,187856744499083,1125899906842624,563570233497249,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(67,1),(1663,1),(7933,1)] [8191] [0,53,5,7,13,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n305 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n307 (hp : ∀ e ∈ ([(139,2),(11,1),(67,1),(1663,1),(3967,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,769464280241979047,4611686018427387904,2308392840725937141,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(67,1),(1663,1),(3967,1),(8191,1)] [] [3,53,5,7,13,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n308 (hp : ∀ e ∈ ([(139,2),(11,1),(67,1),(1663,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,93940212457817,562949953421312,281820637373451,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(67,1),(1663,1),(3967,1)] [4447,7933,8191] [3,0,0,3,3,5,3,7,3,13,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n301 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n306 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n307 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n309 (hp : ∀ e ∈ ([(11,1),(1663,1),(4153,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,196895562223927930187,1180591620717411303424,590686686671783790561,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(4153,1),(8893,1),(16381,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n310 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(4153,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1538333041938394823,9223372036854775808,4614999125815184469,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(4153,1),(8893,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n309 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n311 (hp : ∀ e ∈ ([(11,1),(1663,1),(4153,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,98453790988107788057,590295810358705651712,295361372964323364171,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(4153,1),(8191,1),(8893,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n312 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(4153,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,769213475765667053,4611686018427387904,2307640427297001159,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(4153,1),(8191,1),(8893,1)] [16381,17791] [3,5,0,3,53,7,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n310 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n311 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n313 (hp : ∀ e ∈ ([(11,1),(1663,1),(4153,1),(4447,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,98458851367345946873,590295810358705651712,295376554102037840619,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(4153,1),(4447,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n314 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(4153,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,769253012200611917,4611686018427387904,2307759036601835751,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(4153,1),(4447,1),(16381,1)] [17791] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n313 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
