import OddNextQ17x67x2143B002
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x67x2143n78 (hp : ∀ e ∈ ([(139,1),(2143,1),(7933,1),(8893,1),(16381,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,6299962280648205086053,37778931862957161709568,18899886841944615258159,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(7933,1),(8893,1),(16381,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n79 (hp : ∀ e ∈ ([(139,1),(2143,1),(7933,1),(8893,1),(9151,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3150153261035556786103,18889465931478580854784,9450459783106670358309,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(7933,1),(8893,1),(9151,1),(16381,1)] [17791,18301] [3,0,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n77 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n78 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n80 (hp : ∀ e ∈ ([(2143,1),(7933,1),(8191,1),(8893,1),(17791,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,403199536577815001005627,2417851639229258349412352,1209598609733445003016881,false⟩ := by
  apply witness_split_prime _ [(2143,1),(7933,1),(8191,1),(8893,1),(17791,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n81 (hp : ∀ e ∈ ([(2143,1),(7933,1),(8191,1),(8893,1),(9151,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201610784067733188033577,1208925819614629174706176,604832352203199564100731,false⟩ := by
  apply witness_split_prime _ [(2143,1),(7933,1),(8191,1),(8893,1),(9151,1),(17791,1)] [18301] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n80 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n82 (hp : ∀ e ∈ ([(139,1),(2143,1),(7933,1),(8191,1),(8893,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,3150173435125416510583,18889465931478580854784,9450520305376249531749,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(7933,1),(8191,1),(8893,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n83 (hp : ∀ e ∈ ([(139,1),(2143,1),(7933,1),(8191,1),(8893,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,1575172783172104611133,9444732965739290427392,4725518349516313833399,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(7933,1),(8191,1),(8893,1),(9151,1)] [16381,17791,18301] [3,0,5,0,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n79 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n81 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n82 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n84 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(7933,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6300640857266024691851,37778931862957161709568,18901922571798074075553,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(7933,1),(8893,1),(16381,1),(17791,1)] [] [79,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n85 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(7933,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,49226523475913519879,295147905179352825856,147679570427740559637,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(7933,1),(8893,1),(16381,1)] [17791] [3,5,7,3,3,0,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n84 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n86 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(7933,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3150512744146633798361,18889465931478580854784,9451538232439901395083,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(7933,1),(8191,1),(8893,1),(17791,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n87 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(7933,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,24614764287357770669,147573952589676412928,73844292862073312007,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(7933,1),(8191,1),(8893,1)] [9151,16381,17791] [3,5,0,5,7,3,7,3,0,3,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n83 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n85 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n86 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n88 (hp : ∀ e ∈ ([(2143,1),(4447,1),(7933,1),(16381,1),(17791,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,403220260437640572208603,2417851639229258349412352,1209660781312921716625809,false⟩ := by
  apply witness_split_prime _ [(2143,1),(4447,1),(7933,1),(16381,1),(17791,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n89 (hp : ∀ e ∈ ([(2143,1),(4447,1),(7933,1),(9151,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201621146563840712326153,1208925819614629174706176,604863439691522136978459,false⟩ := by
  apply witness_split_prime _ [(2143,1),(4447,1),(7933,1),(9151,1),(16381,1),(17791,1)] [18301] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n88 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n90 (hp : ∀ e ∈ ([(139,1),(2143,1),(4447,1),(7933,1),(16381,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,3150335349380700328087,18889465931478580854784,9451006048142100984261,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(4447,1),(7933,1),(16381,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n91 (hp : ∀ e ∈ ([(139,1),(2143,1),(4447,1),(7933,1),(9151,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1575253744723391547037,9444732965739290427392,4725761234170174641111,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(4447,1),(7933,1),(9151,1),(16381,1)] [17791,18301] [3,0,3,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n89 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n90 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n92 (hp : ∀ e ∈ ([(2143,1),(4447,1),(7933,1),(8191,1),(17791,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,201622437778201204258633,1208925819614629174706176,604867313334603612775899,false⟩ := by
  apply witness_split_prime _ [(2143,1),(4447,1),(7933,1),(8191,1),(17791,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n93 (hp : ∀ e ∈ ([(2143,1),(4447,1),(7933,1),(8191,1),(9151,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,100816727397864554951683,604462909807314587353088,302450182193593664855049,false⟩ := by
  apply witness_split_prime _ [(2143,1),(4447,1),(7933,1),(8191,1),(9151,1),(17791,1)] [18301] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n92 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n94 (hp : ∀ e ∈ ([(139,1),(2143,1),(4447,1),(7933,1),(8191,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,1575263832902589364957,9444732965739290427392,4725791498707768094871,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(4447,1),(7933,1),(8191,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n95 (hp : ∀ e ∈ ([(139,1),(2143,1),(4447,1),(7933,1),(8191,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,787674954094945373407,4722366482869645213696,2363024862284836120221,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(4447,1),(7933,1),(8191,1),(9151,1)] [16381,17791,18301] [3,0,0,5,3,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n91 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n93 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n94 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n96 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(4447,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3150674675841899449529,18889465931478580854784,9452024027525698348587,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(4447,1),(7933,1),(16381,1),(17791,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n97 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(4447,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,24616029449835536141,147573952589676412928,73848088349506608423,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(4447,1),(7933,1),(16381,1)] [17791] [3,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n96 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n98 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(4447,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1575433506490507196819,9444732965739290427392,4726300519471521590457,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(4447,1),(7933,1),(8191,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n99 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(4447,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,12308766084097605551,73786976294838206464,36926298252292816653,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(4447,1),(7933,1),(8191,1)] [8893,9151,16381,17791] [3,0,5,0,3,3,7,3,7,0,3,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n87 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n95 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n97 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n98 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n100 (hp : ∀ e ∈ ([(139,1),(2143,1),(7933,1),(8893,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,192305308652436163,1152921504606846976,576915925957308489,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(7933,1),(8893,1),(9151,1)] [] [3,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n101 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(7933,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,384631027242904871,2305843009213693952,1153893081728714613,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(7933,1),(8893,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n102 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(7933,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3005098802021459,18014398509481984,9015296406064377,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(7933,1),(8893,1)] [9151,17791] [3,5,5,7,3,7,0,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n100 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n101 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n103 (hp : ∀ e ∈ ([(139,1),(2143,1),(4447,1),(7933,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,96163466499199777,576460752303423488,288490399497599331,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(4447,1),(7933,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
