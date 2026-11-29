import OddNextQ17x67x2143B003
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x67x2143n104 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(4447,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,1502718359674961,9007199254740992,4508155079024883,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(4447,1),(7933,1)] [8191,8893,9151] [0,0,3,3,7,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n99 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n102 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n103 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n105 (hp : ∀ e ∈ ([(2143,1),(3967,1),(8893,1),(16381,1),(17791,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,403225746730661977146043,2417851639229258349412352,1209677240191985931438129,false⟩ := by
  apply witness_split_prime _ [(2143,1),(3967,1),(8893,1),(16381,1),(17791,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n106 (hp : ∀ e ∈ ([(2143,1),(3967,1),(8893,1),(9151,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201623889860241940487593,1208925819614629174706176,604871669580725821462779,false⟩ := by
  apply witness_split_prime _ [(2143,1),(3967,1),(8893,1),(9151,1),(16381,1),(17791,1)] [18301] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n105 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n107 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(8893,1),(16381,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,3150378213454106841847,18889465931478580854784,9451134640362320525541,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(8893,1),(16381,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n108 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(8893,1),(9151,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1575275177931180356797,9444732965739290427392,4725825533793541070391,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(8893,1),(9151,1),(16381,1)] [17791,18301] [3,0,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n106 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n107 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n109 (hp : ∀ e ∈ ([(2143,1),(3967,1),(8191,1),(8893,1),(17791,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,201625181092170945290473,1208925819614629174706176,604875543276512835871419,false⟩ := by
  apply witness_split_prime _ [(2143,1),(3967,1),(8191,1),(8893,1),(17791,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n110 (hp : ∀ e ∈ ([(2143,1),(3967,1),(8191,1),(8893,1),(9151,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,100818099129799263447523,604462909807314587353088,302454297389397790342569,false⟩ := by
  apply witness_split_prime _ [(2143,1),(3967,1),(8191,1),(8893,1),(9151,1),(17791,1)] [18301] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n109 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n111 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(8191,1),(8893,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,1575285266247639896317,9444732965739290427392,4725855798742919688951,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(8191,1),(8893,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n112 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(8191,1),(8893,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,787685671353049160767,4722366482869645213696,2363057014059147482301,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(8191,1),(8893,1),(9151,1)] [16381,17791,18301] [3,0,5,0,3,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n108 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n110 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n111 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n113 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(3967,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3150717544532247567449,18889465931478580854784,9452152633596742702347,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(3967,1),(8893,1),(16381,1),(17791,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n114 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(3967,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,24616364380303659821,147573952589676412928,73849093140910979463,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(3967,1),(8893,1),(16381,1)] [17791] [3,5,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n113 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n115 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(3967,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1575454942144169453939,9444732965739290427392,4726364826432508361817,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(3967,1),(8191,1),(8893,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n116 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(3967,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12308933559554806031,73786976294838206464,36926800678664418093,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(3967,1),(8191,1),(8893,1)] [9151,16381,17791] [3,5,0,3,7,3,7,0,3,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n112 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n114 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n115 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n117 (hp : ∀ e ∈ ([(2143,1),(3967,1),(4447,1),(16381,1),(17791,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,201635544328264231684297,1208925819614629174706176,604906632984792695052891,false⟩ := by
  apply witness_split_prime _ [(2143,1),(3967,1),(4447,1),(16381,1),(17791,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n118 (hp : ∀ e ∈ ([(2143,1),(3967,1),(4447,1),(9151,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,100823281030978962031747,604462909807314587353088,302469843092936886095241,false⟩ := by
  apply witness_split_prime _ [(2143,1),(3967,1),(4447,1),(9151,1),(16381,1),(17791,1)] [18301] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n117 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n119 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(4447,1),(16381,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,1575366233580390546013,9444732965739290427392,4726098700741171638039,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(4447,1),(16381,1),(18301,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n120 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(4447,1),(9151,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,787726157231525812063,4722366482869645213696,2363178471694577436189,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(4447,1),(9151,1),(16381,1)] [17791,18301] [3,0,3,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n118 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n119 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n121 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(4447,1),(8191,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,393887122512876376693,2361183241434822606848,1181661367538629130079,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(4447,1),(8191,1),(9151,1)] [16381] [3,0,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n120 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n122 (hp : ∀ e ∈ ([(11,1),(13,1),(2143,1),(3967,1),(4447,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1575535918198010225171,9444732965739290427392,4726607754594030675513,false⟩ := by
  apply witness_split_prime _ [(11,1),(13,1),(2143,1),(3967,1),(4447,1),(16381,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n123 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(3967,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12309566220534170159,73786976294838206464,36928698661602510477,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(3967,1),(4447,1),(16381,1)] [17791] [3,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n122 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n124 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(3967,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6155158837213563749,36893488147419103232,18465476511640691247,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(3967,1),(4447,1),(8191,1)] [8893,9151,16381] [3,0,0,3,3,7,3,7,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n116 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n121 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n123 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n125 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(8893,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,96164774917964737,576460752303423488,288494324753894211,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(8893,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n126 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(3967,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1502738805952241,9007199254740992,4508216417856723,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(3967,1),(8893,1)] [9151] [3,7,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n125 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n127 (hp : ∀ e ∈ ([(139,1),(2143,1),(3967,1),(4447,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,48087794226941323,288230376151711744,144263382680823969,false⟩ := by
  apply witness_split_prime _ [(139,1),(2143,1),(3967,1),(4447,1),(9151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n128 (hp : ∀ e ∈ ([(139,1),(11,1),(13,1),(2143,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,751453892957339,4503599627370496,2254361678872017,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(13,1),(2143,1),(3967,1),(4447,1)] [7933,8191,8893,9151] [0,0,0,3,5,3,3,7,3,0,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddNextQ17x67x2143n104 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n124 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n126 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9151 6 143 (by decide) (by decide)]
    exact OddNextQ17x67x2143n127 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n129 (hp : ∀ e ∈ ([(139,2),(2143,1),(7933,1),(8191,1),(9151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9151,24620377472272859659,147573952589676412928,73861132416818578977,false⟩ := by
  apply witness_split_prime _ [(139,2),(2143,1),(7933,1),(8191,1),(9151,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
