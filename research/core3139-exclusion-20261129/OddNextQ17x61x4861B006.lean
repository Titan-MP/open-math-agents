import OddNextQ17x61x4861B005
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x61x4861n144 (hp : ∀ e ∈ ([(139,1),(4861,1),(17791,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,375428009934559,2251799813685248,1126284029803677,false⟩ := by
  apply witness_split_prime _ [(139,1),(4861,1),(17791,1),(31231,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n145 (hp : ∀ e ∈ ([(139,1),(61,1),(4861,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,733281310429,4398046511104,2199843931287,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(4861,1),(17791,1)] [31231] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n144 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n146 (hp : ∀ e ∈ ([(139,2),(61,1),(4861,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4861,5729082241,34359738368,17187246723,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(4861,1)] [8191,9721,17791] [0,3,0,3,37,3,3,0,31] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n135 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9721 1 4861 (by decide) (by decide)]
    exact OddNextQ17x61x4861n143 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n145 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
