import OddNextWitnessPrime
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x67x2143n0 (hp : ∀ e ∈ ([(2143,1),(2287,1),(16381,1),(17791,1),(63463,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,6448844107144842919792099,38685626227668133590597632,19346532321434528759376297,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(16381,1),(17791,1),(63463,1),(71143,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n1 (hp : ∀ e ∈ ([(2143,1),(2287,1),(8893,1),(16381,1),(17791,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,806116844170741859152849,4835703278458516698824704,2418350532512225577458547,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(8893,1),(16381,1),(17791,1),(63463,1)] [71143] [3,3,3,0,11,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddNextQ17x67x2143n0 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n2 (hp : ∀ e ∈ ([(2143,1),(2287,1),(7933,1),(16381,1),(17791,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,806118215369270896155409,4835703278458516698824704,2418354646107812688466227,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(7933,1),(16381,1),(17791,1),(71143,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n3 (hp : ∀ e ∈ ([(2143,1),(2287,1),(7933,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,100766193290681108183659,604462909807314587353088,302298579872043324550977,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(7933,1),(8893,1),(16381,1),(17791,1)] [63463,71143] [7,3,7,3,181,3,3,0,3,0,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddNextQ17x67x2143n1 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddNextQ17x67x2143n2 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n4 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(7933,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,787280134191707831911,4722366482869645213696,2361840402575123495733,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(7933,1),(8893,1),(16381,1)] [17791] [3,7,181,5,3,3,5,3,7,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n3 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n5 (hp : ∀ e ∈ ([(2143,1),(2287,1),(7933,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,50386172348694765712249,302231454903657293676544,151158517046084297136747,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(7933,1),(8191,1),(8893,1),(17791,1)] [] [7,7,3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n6 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(7933,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,393664097378931619021,2361183241434822606848,1180992292136794857063,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(7933,1),(8191,1),(8893,1)] [16381,17791] [3,7,5,3,0,3,5,3,3,5,3,7,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n4 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n5 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n7 (hp : ∀ e ∈ ([(2143,1),(2287,1),(4447,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,50388762123429538748761,302231454903657293676544,151166286370288616246283,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(4447,1),(7933,1),(16381,1),(17791,1)] [] [7,7,181,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n8 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(4447,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,393684331131285812269,2361183241434822606848,1181052993393857436807,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(4447,1),(7933,1),(16381,1)] [17791] [3,7,181,3,3,5,5,3,7,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n7 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n9 (hp : ∀ e ∈ ([(2143,1),(2287,1),(4447,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,25195919086320209504371,151115727451828646838272,75587757258960628513113,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(4447,1),(7933,1),(8191,1),(17791,1)] [] [7,7,3,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n10 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(4447,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,196854182058260306959,1180591620717411303424,590562546174780920877,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(4447,1),(7933,1),(8191,1)] [8893,16381,17791] [3,7,0,3,5,3,0,3,3,5,3,7,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n6 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n8 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n9 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n11 (hp : ∀ e ∈ ([(2143,1),(2287,1),(7933,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6151406708423240839,36893488147419103232,18454220125269722517,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(7933,1),(8893,1),(17791,1)] [] [7,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n12 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(7933,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,48060566155406131,288230376151711744,144181698466218393,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(7933,1),(8893,1)] [17791] [3,5,5,3,5,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n11 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n13 (hp : ∀ e ∈ ([(2143,1),(2287,1),(4447,1),(7933,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3076049210880259981,18446744073709551616,9228147632640779943,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(4447,1),(7933,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n14 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(4447,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,24032985234801649,144115188075855872,72098955704404947,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(4447,1),(7933,1)] [8191,8893,17791] [0,3,5,0,3,3,5,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n10 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n12 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n13 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n15 (hp : ∀ e ∈ ([(2143,1),(2287,1),(3967,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,50389447722694057250041,302231454903657293676544,151168343168082171750123,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(3967,1),(8893,1),(16381,1),(17791,1)] [] [7,7,181,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n16 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,393689687676604685389,2361183241434822606848,1181069063029814056167,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(8893,1),(16381,1)] [17791] [3,7,181,5,3,5,5,3,7,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n15 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n17 (hp : ∀ e ∈ ([(2143,1),(2287,1),(3967,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,25196261906879129658451,151115727451828646838272,75588785720637388975353,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(3967,1),(8191,1),(8893,1),(17791,1)] [] [7,7,3,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n18 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,196856860494418471279,1180591620717411303424,590570581483255413837,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(8191,1),(8893,1)] [16381,17791] [3,7,5,0,3,3,5,3,5,7,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n16 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n17 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n19 (hp : ∀ e ∈ ([(2143,1),(2287,1),(3967,1),(4447,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,25197556957474471223539,151115727451828646838272,75592670872423413670617,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(3967,1),(4447,1),(16381,1),(17791,1)] [] [7,181,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n20 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,196866978645885644431,1180591620717411303424,590600935937656933293,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(4447,1),(16381,1)] [17791] [3,3,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n19 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n21 (hp : ∀ e ∈ ([(2143,1),(2287,1),(3967,1),(4447,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12599547587978352590929,75557863725914323419136,37798642763935057772787,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(3967,1),(4447,1),(8191,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n22 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,98439498326625316741,590295810358705651712,295318494979875950223,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(4447,1),(8191,1)] [8893,16381,17791] [3,0,0,3,3,3,5,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n18 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n20 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n21 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n23 (hp : ∀ e ∈ ([(2143,1),(2287,1),(3967,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3076091064202066861,18446744073709551616,9228273192606200583,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(3967,1),(8893,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n24 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,24033312232257169,144115188075855872,72099936696771507,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(8893,1)] [17791] [3,5,3,3,5,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n23 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n25 (hp : ∀ e ∈ ([(2143,1),(2287,1),(3967,1),(4447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1538218482233958319,9223372036854775808,4614655446701874957,false⟩ := by
  apply witness_split_prime _ [(2143,1),(2287,1),(3967,1),(4447,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
