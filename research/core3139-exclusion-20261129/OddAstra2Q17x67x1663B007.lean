import OddAstra2Q17x67x1663B006
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n245 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,192234971869121291,1152921504606846976,576704915607363873,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8893,1)] [17791] [3,7,5,3,3,5,7,3,53,3,7,3,3,3,0,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n244 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n246 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12303730081113161141,73786976294838206464,36911190243339483423,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(17791,1)] [] [7,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n247 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,96128294152927289,576460752303423488,288384882458781867,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(4447,1)] [7933,8191,8893,17791] [0,3,0,3,0,3,3,7,3,53,3,3,7,3,3,0,5,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n228 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n243 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n245 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n246 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n248 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12597957240725570411423,75557863725914323419136,37793871722176711234269,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1)] [] [7,7,181,3,3,3,3,5,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n249 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(2143,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,98427073040349293867,590295810358705651712,295281219121047881601,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(2143,1),(7933,1),(16381,1)] [17791] [3,7,181,3,7,3,3,3,3,0,3,17,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n248 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n250 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6299363149916558649653,37778931862957161709568,18898089449749675948959,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(17791,1)] [] [7,7,3,3,3,3,3,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n251 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(2143,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,49216540826170628537,295147905179352825856,147649622478511885611,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(2143,1),(7933,1),(8191,1)] [16381,17791] [3,7,0,3,5,3,3,7,3,53,3,7,3,3,0,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n249 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n250 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n252 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,769059107546887883,4611686018427387904,2307177322640663649,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(17791,1)] [] [3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n253 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(2143,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,6008611991963207,36028797018963968,18025835975889621,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(2143,1),(7933,1)] [8191,17791] [0,3,5,3,7,53,7,3,3,0,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n251 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n252 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n254 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6299772642626791607477,37778931862957161709568,18899317927880374822431,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(17791,1)] [] [7,181,5,3,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n255 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(2143,1),(3967,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,49219740167788434233,295147905179352825856,147659220503365302699,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(2143,1),(3967,1),(16381,1)] [17791] [3,7,3,3,0,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n254 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n256 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3150078610326356758247,18889465931478580854784,9450235830979070274741,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(17791,1)] [] [3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n257 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(2143,1),(3967,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,24611372426247180563,147573952589676412928,73834117278741541689,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(2143,1),(3967,1),(8191,1)] [16381,17791] [3,0,3,3,7,53,3,7,3,3,0,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n255 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n256 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n258 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,384578025921909017,2305843009213693952,1153734077765727051,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n259 (hp : ∀ e ∈ ([(139,2),(11,1),(1663,1),(2143,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,3004684705926893,18014398509481984,9014054117780679,false⟩ := by
  apply witness_split_prime _ [(139,2),(11,1),(1663,1),(2143,1),(3967,1)] [4447,7933,8191,17791] [3,0,3,0,3,5,3,7,3,53,3,7,0,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n247 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n253 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n257 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n258 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n260 (hp : ∀ e ∈ ([(31,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3149617838965134646307,18889465931478580854784,9448853516895403938921,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1)] [] [7,7,181,3,3,3,3,3,3,139] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n261 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(34471,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨34471,196856468796232883957,1180591620717411303424,590569406388698651871,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(34471,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n262 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,24607772447650706303,147573952589676412928,73823317342952118909,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1)] [17791,34471] [3,7,181,5,3,7,3,3,3,0,3,17,3,139,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n260 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 34471 3 4309 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n261 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n263 (hp : ∀ e ∈ ([(31,1),(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1574905055794116225377,9444732965739290427392,4724715167382348676131,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(17791,1)] [] [7,7,3,3,3,3,3,3,139] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n264 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12304637330975333333,73786976294838206464,36913911992925999999,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(8191,1),(8893,1)] [16381,17791] [3,5,0,7,53,3,7,3,3,0,3,17,59,3,3,139,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n262 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n263 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n265 (hp : ∀ e ∈ ([(31,1),(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1574986003584611916353,9444732965739290427392,4724958010753835749059,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(17791,1)] [] [7,181,3,3,3,139] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n266 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12305269771134902837,73786976294838206464,36915809313404708511,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(4447,1),(16381,1)] [17791] [3,3,7,3,3,0,17,139,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n265 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n267 (hp : ∀ e ∈ ([(31,1),(11,1),(1663,1),(2143,1),(4447,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,787541075353248043883,4722366482869645213696,2362623226059744131649,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(1663,1),(2143,1),(4447,1),(8191,1),(17791,1)] [] [3,3,139] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n268 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6153010481372687207,36893488147419103232,18459031444118061621,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(4447,1),(8191,1)] [8893,16381,17791] [3,0,0,3,3,7,53,3,7,3,3,0,3,17,59,3,139,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n264 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n266 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n267 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n269 (hp : ∀ e ∈ ([(31,1),(11,1),(1663,1),(2143,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,192272623097804447,1152921504606846976,576817869293413341,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(1663,1),(2143,1),(8893,1),(17791,1)] [] [3,139] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n270 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1502214299960363,9007199254740992,4506642899881089,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(8893,1)] [17791] [3,5,7,53,7,3,3,0,3,59,3,139,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n269 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n271 (hp : ∀ e ∈ ([(31,1),(11,1),(1663,1),(2143,1),(4447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,96147121884171413,576460752303423488,288441365652514239,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(1663,1),(2143,1),(4447,1),(17791,1)] [] [139] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n272 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,751191610471577,4503599627370496,2253574831414731,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(4447,1)] [8191,8893,17791] [0,3,0,3,3,7,3,53,3,7,3,0,5,3,3,59,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n268 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n270 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n271 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n273 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,49229380368396909461,295147905179352825856,147688141105190728383,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(16381,1),(17791,1)] [] [3,139] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n274 (hp : ∀ e ∈ ([(31,1),(139,2),(11,1),(1663,1),(2143,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,384626152054812569,2305843009213693952,1153878456164437707,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(11,1),(1663,1),(2143,1),(16381,1)] [17791] [3,7,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n273 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n275 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(1663,1),(2143,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,24616192820800872071,147573952589676412928,73848578462402616213,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(1663,1),(2143,1),(8191,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n276 (hp : ∀ e ∈ ([(31,1),(139,2),(11,1),(1663,1),(2143,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,192324816035710259,1152921504606846976,576974448107130777,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(11,1),(1663,1),(2143,1),(8191,1)] [16381,17791] [3,0,3,7,53,7,3,0,3,59,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n274 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n275 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n277 (hp : ∀ e ∈ ([(31,1),(139,2),(11,1),(1663,1),(2143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2143,23480016607949,140737488355328,70440049823847,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,2),(11,1),(1663,1),(2143,1)] [3967,4447,8191] [3,0,5,3,5,3,53,5,3,7,3,0,3,3,5,3,0,3,3,5,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n259 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n272 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n276 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n278 (hp : ∀ e ∈ ([(11,1),(1663,1),(7933,1),(8893,1),(16381,1),(17791,1),(34303,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨34303,12901599446227879250604521,77371252455336267181195264,38704798338683637751813563,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(7933,1),(8893,1),(16381,1),(17791,1),(34303,1)] [] [7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n279 (hp : ∀ e ∈ ([(11,1),(67,1),(1663,1),(7933,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,25199171002456575512069,151115727451828646838272,75597513007369726536207,false⟩ := by
  apply witness_split_prime _ [(11,1),(67,1),(1663,1),(7933,1),(8893,1),(16381,1),(17791,1)] [34303] [7,181,3,3,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 34303 9 67 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n278 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
