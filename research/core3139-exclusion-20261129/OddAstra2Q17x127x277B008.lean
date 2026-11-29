import OddAstra2Q17x127x277B007
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n280 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(991,1),(1087,1),(2287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2287,12046687746471799,72057594037927936,36140063239415397,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(991,1),(1087,1),(2287,1)] [4447] [3,17,3,3,3,17,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n279 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n281 (hp : ∀ e ∈ ([(11,1),(277,1),(991,1),(1087,1),(3301,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,48182386448389853,288230376151711744,144547159345169559,false⟩ := by
  apply witness_split_prime _ [(11,1),(277,1),(991,1),(1087,1),(3301,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n282 (hp : ∀ e ∈ ([(139,1),(11,1),(277,1),(991,1),(1087,1),(3301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3301,1506038164228961,9007199254740992,4518114492686883,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(277,1),(991,1),(1087,1),(3301,1)] [4447] [3,3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n281 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n283 (hp : ∀ e ∈ ([(11,1),(127,1),(277,1),(991,1),(1087,1),(3613,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3613,1506077551591349,9007199254740992,4518232654774047,false⟩ := by
  apply witness_split_prime _ [(11,1),(127,1),(277,1),(991,1),(1087,1),(3613,1)] [] [3,3,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n284 (hp : ∀ e ∈ ([(11,1),(13,1),(127,1),(277,1),(991,1),(1087,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,24098491374217403,144115188075855872,72295474122652209,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(127,1),(277,1),(991,1),(1087,1),(4447,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n285 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(127,1),(277,1),(991,1),(1087,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1087,753247200588311,4503599627370496,2259741601764933,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(127,1),(277,1),(991,1),(1087,1)] [1663,2287,3301,3613,4447] [23,3,41,3,7,3,3,5,3,3,17,0,3,0,3,5,3,3,0,3,11,3,0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1663 7 13 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n278 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2287 4 143 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n280 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3301 1 1651 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n282 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3613 1 1807 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n283 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n284 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n286 (hp : ∀ e ∈ ([(11,1),(17,1),(127,1),(277,1),(991,1),(1663,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,48212331019779223,288230376151711744,144636993059337669,false⟩ := by
  apply witness_split_prime _ [(11,1),(17,1),(127,1),(277,1),(991,1),(1663,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n287 (hp : ∀ e ∈ ([(139,1),(11,1),(17,1),(127,1),(277,1),(991,1),(1663,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1663,1506974142511651,9007199254740992,4520922427534953,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(17,1),(127,1),(277,1),(991,1),(1663,1)] [4447] [23,3,5,7,3,5,3,3,17,3,19,3,5,3,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n286 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n288 (hp : ∀ e ∈ ([(139,1),(17,1),(127,1),(277,1),(991,1),(2287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2287,188402660248409,1125899906842624,565207980745227,false⟩ := by
  apply witness_split_prime _ [(139,1),(17,1),(127,1),(277,1),(991,1),(2287,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n289 (hp : ∀ e ∈ ([(139,1),(11,1),(17,1),(277,1),(991,1),(3301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3301,23553494748751,140737488355328,70660484246253,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(17,1),(277,1),(991,1),(3301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n290 (hp : ∀ e ∈ ([(11,1),(17,1),(127,1),(277,1),(991,1),(3613,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3613,23554110742459,140737488355328,70662332227377,false⟩ := by
  apply witness_split_prime _ [(11,1),(17,1),(127,1),(277,1),(991,1),(3613,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n291 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(17,1),(127,1),(277,1),(991,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨991,11780315004601,70368744177664,35340945013803,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(17,1),(127,1),(277,1),(991,1)] [1087,1663,2287,3301,3613] [3,23,7,3,3,5,5,3,17,0,3,0,3,0,3,5,3,5,3,5,3,3,0,11,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1087 6 17 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n285 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1663 7 13 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n287 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2287 4 143 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n288 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3301 1 1651 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n289 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3613 1 1807 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n290 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n292 (hp : ∀ e ∈ ([(11,1),(127,1),(277,1),(1087,1),(1663,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,12340344912921562361,73786976294838206464,37021034738764687083,false⟩ := by
  apply witness_split_prime _ [(11,1),(127,1),(277,1),(1087,1),(1663,1),(3967,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n293 (hp : ∀ e ∈ ([(139,1),(11,1),(127,1),(277,1),(1087,1),(1663,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,385722496716010157,2305843009213693952,1157167490148030471,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(127,1),(277,1),(1087,1),(1663,1),(3967,1)] [4447] [3,3,3,17,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n292 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n294 (hp : ∀ e ∈ ([(31,1),(11,1),(127,1),(277,1),(1087,1),(1663,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,96433247365910873,576460752303423488,289299742097732619,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(127,1),(277,1),(1087,1),(1663,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n295 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(127,1),(277,1),(1087,1),(1663,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1663,3014216636802701,18014398509481984,9042649910408103,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(127,1),(277,1),(1087,1),(1663,1)] [3967,4447] [23,3,5,41,3,5,3,3,17,5,3,3,0,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n293 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n294 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n296 (hp : ∀ e ∈ ([(31,1),(139,1),(127,1),(277,1),(1087,1),(2287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2287,376838869970359,2251799813685248,1130516609911077,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(127,1),(277,1),(1087,1),(2287,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n297 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(277,1),(1087,1),(3301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3301,47111183744801,281474976710656,141333551234403,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(277,1),(1087,1),(3301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n298 (hp : ∀ e ∈ ([(31,1),(11,1),(127,1),(277,1),(1087,1),(3613,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3613,47112415841909,281474976710656,141337247525727,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(127,1),(277,1),(1087,1),(3613,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n299 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(127,1),(277,1),(1087,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,3015269066330807,18014398509481984,9045807198992421,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(127,1),(277,1),(1087,1),(3967,1)] [] [3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n300 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(13,1),(127,1),(277,1),(1087,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1087,23562727768151,140737488355328,70688183304453,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(13,1),(127,1),(277,1),(1087,1)] [1663,2287,3301,3613,3967] [23,41,3,5,3,0,3,0,3,5,3,3,0,11,3,0,3,3,0,3,11,29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1663 7 13 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n295 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2287 4 143 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n296 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3301 1 1651 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n297 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3613 1 1807 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n298 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n299 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n301 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(17,1),(127,1),(277,1),(1663,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1663,47140462581091,281474976710656,141421387743273,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(17,1),(127,1),(277,1),(1663,1)] [] [23,5,5,3,3,5,3,3,3,3,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n302 (hp : ∀ e ∈ ([(31,1),(139,1),(17,1),(127,1),(277,1),(2287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2287,5893524185369,35184372088832,17680572556107,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(17,1),(127,1),(277,1),(2287,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n303 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(17,1),(277,1),(3301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3301,736789442191,4398046511104,2210368326573,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(17,1),(277,1),(3301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n304 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(13,1),(17,1),(127,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,368506322041,2199023255552,1105518966123,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(13,1),(17,1),(127,1),(277,1)] [373,571,883,991,1087,1663,2287,3301] [7,3,23,7,3,5,3,5,3,3,0,3,5,3,0,0,3,0,3,3,19,3,5,3,0,3,5,3,3,0,3,0,3,11,3,3,3,0,3,3,7,5,3,11,3,29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 373 1 187 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n167 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 571 2 143 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n273 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 883 2 221 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n276 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 991 5 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n291 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1087 6 17 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n300 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1663 7 13 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n301 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2287 4 143 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n302 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3301 1 1651 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n303 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
