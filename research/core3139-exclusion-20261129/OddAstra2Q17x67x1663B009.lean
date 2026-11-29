import OddAstra2Q17x67x1663B008
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n315 (hp : ∀ e ∈ ([(11,1),(1663,1),(4153,1),(4447,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,49232430959644139603,295147905179352825856,147697292878932418809,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(4153,1),(4447,1),(8191,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n316 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(4153,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,384649986138527087,2305843009213693952,1153949958415581261,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(4153,1),(4447,1),(8191,1)] [8893,16381,17791] [3,0,0,3,5,3,53,7,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n312 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n314 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n315 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n317 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(4153,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,93909592939283,562949953421312,281728778817849,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(4153,1),(8893,1)] [] [53,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n318 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(4153,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,46960076442257,281474976710656,140880229326771,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(4153,1),(4447,1)] [8191,8893] [0,0,5,3,53,3,7,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n316 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n317 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n319 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(4153,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,12023015082809819,72057594037927936,36069045248429457,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(4153,1),(8191,1)] [] [5,53,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n320 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(4153,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4153,1467832387109,8796093022208,4403497161327,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(4153,1)] [4447,8191] [0,5,3,3,7,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n318 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n319 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n321 (hp : ∀ e ∈ ([(31,1),(11,1),(67,1),(1663,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,98471486332554372983,590295810358705651712,295414458997663118949,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(67,1),(1663,1),(8893,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n322 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(67,1),(1663,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,769351728414651107,4611686018427387904,2308055185243953321,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(67,1),(1663,1),(8893,1),(16381,1)] [17791] [3,5,3,0,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n321 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n323 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(67,1),(1663,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,384699347258678177,2305843009213693952,1154098041776034531,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(67,1),(1663,1),(8191,1),(8893,1)] [16381] [3,0,53,3,7,13,3,3,59,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n322 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n324 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(67,1),(1663,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,192371302964055083,1152921504606846976,577113908892165249,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(67,1),(1663,1),(4447,1),(8191,1)] [8893] [0,53,5,7,13,3,3,59,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n323 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n325 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(67,1),(1663,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,46966102705247,281474976710656,140898308115741,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(67,1),(1663,1),(8893,1)] [] [53,7,13,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n326 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(67,1),(1663,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,23485691974613,140737488355328,70457075923839,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(67,1),(1663,1),(4447,1)] [8191,8893] [0,0,3,5,3,7,3,13,3,5,3,3,3,5,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n324 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n325 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n327 (hp : ∀ e ∈ ([(31,1),(139,2),(11,1),(67,1),(1663,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6012955051046471,36028797018963968,18038865153139413,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(11,1),(67,1),(1663,1),(8191,1)] [] [5,7,13,3,3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n328 (hp : ∀ e ∈ ([(31,1),(139,2),(11,1),(67,1),(1663,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1663,734092913081,4398046511104,2202278739243,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(11,1),(67,1),(1663,1)] [2143,3967,4153,4447,8191] [23,3,0,5,3,0,3,5,5,3,7,3,3,0,3,3,5,3,0,3,0,3,3,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 2143 5 67 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n277 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n308 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4153 1 2077 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n320 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n326 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n327 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
