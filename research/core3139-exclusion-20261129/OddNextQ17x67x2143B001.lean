import OddNextQ17x67x2143B000
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x67x2143n26 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,12018007364989051,72057594037927936,36054022094967153,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(4447,1)] [7933,8191,8893,17791] [0,3,0,3,0,3,17,3,5,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddNextQ17x67x2143n14 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n22 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n24 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n25 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n27 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1575002908737734626957,9444732965739290427392,4725008726213203880871,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(7933,1),(16381,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n28 (hp : ∀ e ∈ ([(139,2),(2143,1),(2287,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12305401850067175153,73786976294838206464,36916205550201525459,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(2287,1),(7933,1),(16381,1)] [17791] [3,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n27 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n29 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,787549528445808212527,4722366482869645213696,2362648585337424637581,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(7933,1),(8191,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n30 (hp : ∀ e ∈ ([(139,2),(2143,1),(2287,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6153076524870290683,36893488147419103232,18459229574610872049,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(2287,1),(7933,1),(8191,1)] [16381,17791] [3,0,5,3,5,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n28 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n29 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n31 (hp : ∀ e ∈ ([(139,2),(2143,1),(2287,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,751199673406213,4503599627370496,2253599020218639,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(2287,1),(7933,1)] [8191] [0,3,5,3,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n30 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n32 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,787600723429042388143,4722366482869645213696,2362802170287127164429,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(16381,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n33 (hp : ∀ e ∈ ([(139,2),(2143,1),(2287,1),(3967,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6153476508157882747,36893488147419103232,18460429524473648241,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(2287,1),(3967,1),(16381,1)] [17791] [3,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n32 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n34 (hp : ∀ e ∈ ([(139,1),(2143,1),(2287,1),(3967,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,393824401782997753573,2361183241434822606848,1181473205348993260719,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(2287,1),(3967,1),(8191,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n35 (hp : ∀ e ∈ ([(139,2),(2143,1),(2287,1),(3967,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,3076926077670546217,18446744073709551616,9230778233011638651,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(2287,1),(3967,1),(8191,1)] [16381,17791] [3,0,3,3,5,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n33 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n34 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n36 (hp : ∀ e ∈ ([(139,2),(2143,1),(2287,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,375647183209687,2251799813685248,1126941549629061,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(2287,1),(3967,1)] [4447,7933,8191] [3,0,0,17,3,5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n26 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddNextQ17x67x2143n31 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n35 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n37 (hp : ∀ e ∈ ([(31,1),(2143,1),(2287,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,393766795917195809113,2361183241434822606848,1181300387751587427339,false⟩ := by
  apply witness_split_prime _ [(31,1),(2143,1),(2287,1),(8893,1),(16381,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n38 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(2287,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3076476006547704877,18446744073709551616,9229428019643114631,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(2287,1),(8893,1),(16381,1)] [17791] [3,5,5,7,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n37 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n39 (hp : ∀ e ∈ ([(31,1),(2143,1),(2287,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,196895416968301744243,1180591620717411303424,590686250904905232729,false⟩ := by
  apply witness_split_prime _ [(31,1),(2143,1),(2287,1),(8191,1),(8893,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n40 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(2287,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1538331907065029647,9223372036854775808,4614995721195088941,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(2287,1),(8191,1),(8893,1)] [16381,17791] [3,5,0,3,5,7,3,0,59,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n38 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n39 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n41 (hp : ∀ e ∈ ([(31,1),(2143,1),(2287,1),(4447,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,196905537101514647827,1180591620717411303424,590716611304543943481,false⟩ := by
  apply witness_split_prime _ [(31,1),(2143,1),(2287,1),(4447,1),(16381,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n42 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(2287,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1538410975049774383,9223372036854775808,4615232925149323149,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(2287,1),(4447,1),(16381,1)] [17791] [3,3,5,7,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n41 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n43 (hp : ∀ e ∈ ([(31,1),(2143,1),(2287,1),(4447,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,98458778731366002097,590295810358705651712,295376336194098006291,false⟩ := by
  apply witness_split_prime _ [(31,1),(2143,1),(2287,1),(4447,1),(8191,1),(17791,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n44 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(2287,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,769252444700122213,4611686018427387904,2307757334100366639,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(2287,1),(4447,1),(8191,1)] [8893,16381,17791] [3,0,0,3,3,5,3,7,3,0,59,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n40 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n42 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n43 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n45 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(2287,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,187807582354417,1125899906842624,563422747063251,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(2287,1),(8893,1)] [] [3,3,3,59] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n46 (hp : ∀ e ∈ ([(31,1),(139,1),(2143,1),(2287,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,93914350470043,562949953421312,281743051410129,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(2143,1),(2287,1),(4447,1)] [8191,8893] [0,0,17,3,3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n44 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n45 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n47 (hp : ∀ e ∈ ([(31,1),(139,2),(2143,1),(2287,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,24044544594854281,144115188075855872,72133633784562843,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(2143,1),(2287,1),(8191,1)] [] [3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n48 (hp : ∀ e ∈ ([(31,1),(139,2),(2143,1),(2287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2287,2935483407991,17592186044416,8806450223973,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(2143,1),(2287,1)] [3967,4447,8191] [3,0,17,3,5,3,0,3,0,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddNextQ17x67x2143n36 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n46 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n47 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n49 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(7933,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,98425804824834281861,590295810358705651712,295277414474502845583,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(7933,1),(8893,1),(16381,1)] [] [3,7,181,5,3,3,7,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n50 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(7933,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,49215906679703168471,295147905179352825856,147647720039109505413,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(7933,1),(8191,1),(8893,1)] [16381] [3,5,0,5,3,3,7,7,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n49 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n51 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(4447,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,49218436304513443319,295147905179352825856,147655308913540329957,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(4447,1),(7933,1),(16381,1)] [] [3,3,7,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
