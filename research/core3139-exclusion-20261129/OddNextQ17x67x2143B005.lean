import OddNextQ17x67x2143B004
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x67x2143n130 (hp : ∀ e ∈ ([(139,2),(11,1),(13,1),(2143,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,384735436404220187,2305843009213693952,1154206309212660561,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(13,1),(2143,1),(7933,1),(8191,1)] [9151] [5,3,3,7,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n129 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n131 (hp : ∀ e ∈ ([(139,2),(2143,1),(7933,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,3005784088911349,18014398509481984,9017352266734047,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(7933,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n132 (hp : ∀ e ∈ ([(139,2),(11,1),(13,1),(2143,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,46970508656357,281474976710656,140911525969071,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(13,1),(2143,1),(7933,1)] [8191,9151] [0,3,7,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n130 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n131 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n133 (hp : ∀ e ∈ ([(139,2),(2143,1),(3967,1),(8191,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,12311740505799374041,73786976294838206464,36935221517398122123,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(3967,1),(8191,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n134 (hp : ∀ e ∈ ([(139,2),(11,1),(13,1),(2143,1),(3967,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,192391967252683913,1152921504606846976,577175901758051739,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(13,1),(2143,1),(3967,1),(8191,1)] [9151] [3,3,7,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n133 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n135 (hp : ∀ e ∈ ([(139,2),(2143,1),(3967,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,1503081492589351,9007199254740992,4509244477768053,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(3967,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n136 (hp : ∀ e ∈ ([(139,2),(11,1),(13,1),(2143,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,23488214778743,140737488355328,70464644336229,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(13,1),(2143,1),(3967,1)] [4447,7933,8191,9151] [3,0,0,5,3,5,3,7,3,0,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n128 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddNextQ17x67x2143n132 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n134 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n135 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n137 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(8191,1),(8893,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,6155345553805022431,36893488147419103232,18466036661415067293,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(8191,1),(8893,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n138 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(13,1),(2143,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,96187784307083183,576460752303423488,288563352921249549,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(13,1),(2143,1),(8191,1),(8893,1)] [9151] [3,7,0,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n137 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n139 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(4447,1),(8191,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,3078018855028779349,18446744073709551616,9234056565086338047,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(4447,1),(8191,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n140 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(13,1),(2143,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,48099300215180357,288230376151711744,144297900645541071,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(13,1),(2143,1),(4447,1),(8191,1)] [8893,9151] [0,3,3,7,0,3,3,5,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n138 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n139 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n141 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(8893,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,751476688292641,4503599627370496,2254430064877923,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(8893,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n142 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(13,1),(2143,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,11743106373713,70368744177664,35229319121139,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(13,1),(2143,1),(8893,1)] [9151] [7,0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n141 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n143 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(4447,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,375780595168939,2251799813685248,1127341785506817,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(4447,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n144 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(13,1),(2143,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,5872213431227,35184372088832,17616640293681,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(13,1),(2143,1),(4447,1)] [8191,8893,9151] [0,0,3,5,3,7,3,0,3,3,5,3,3,5,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n140 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n142 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n143 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n145 (hp : ∀ e ∈ ([(31,1),(139,2),(2143,1),(8191,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,96209719102541113,576460752303423488,288629157307623339,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(2143,1),(8191,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n146 (hp : ∀ e ∈ ([(31,1),(139,2),(11,1),(13,1),(2143,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,1503441135576809,9007199254740992,4510323406730427,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(11,1),(13,1),(2143,1),(8191,1)] [9151] [3,7,0,3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n145 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n147 (hp : ∀ e ∈ ([(31,1),(139,2),(2143,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,11745784287943,70368744177664,35237352863829,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(2143,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n148 (hp : ∀ e ∈ ([(31,1),(139,2),(11,1),(13,1),(2143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2143,183547934999,1099511627776,550643804997,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(11,1),(13,1),(2143,1)] [2287,3613,3967,4447,8191,9151] [3,0,5,3,3,5,5,3,0,3,0,3,0,3,0,3,3,5,0,3,11,3,3,5,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 2287 4 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n48 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3613 1 1807 (by decide) (by decide)]
    exact OddNextQ17x67x2143n75 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddNextQ17x67x2143n136 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n144 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n146 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n147 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
