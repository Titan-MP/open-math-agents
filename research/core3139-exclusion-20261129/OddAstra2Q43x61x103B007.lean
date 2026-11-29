import OddAstra2Q43x61x103B006
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n490 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3227648388888266858765513,19342813113834066795298816,9682945166664800576296539,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(12241,1),(16381,1)] [17791] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n489 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n491 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,1613922712495195277464643,9671406556917033397649408,4841768137485585832393929,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(12241,1)] [15583,16381] [3,0,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n488 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n490 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n492 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6609968170920198671095999013,39614081257132168796771975168,19829904512760596013287997039,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(15583,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n493 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51643278947664977532591977,309485009821345068724781056,154929836842994932597775931,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(15583,1),(16381,1)] [17791] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n492 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n494 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25823215790264564493587747,154742504910672534362390528,77469647370793693480763241,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8191,1),(15583,1)] [16381] [3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n493 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n495 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1613956032054985821624353,9671406556917033397649408,4841868096164957464873059,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n496 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,807027279077125258831883,4835703278458516698824704,2421081837231375776495649,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8191,1)] [8863,11953,12241,15583,16381] [3,0,0,3,0,0,17,5,3,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n477 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n484 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n491 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n494 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n495 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n497 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8863,1),(11953,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,12607833108583553559743,75557863725914323419136,37823499325750660679229,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8863,1),(11953,1),(12241,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n498 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,6304431538080216594983,37778931862957161709568,18913294614240649784949,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(11953,1)] [12241] [0,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n497 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n499 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(823,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,201729260811163155603983,1208925819614629174706176,605187782433489466811949,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(823,1),(8863,1),(12241,1),(15583,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n500 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,6304443946289960648087,37778931862957161709568,18913331838869881944261,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(12241,1)] [15583] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n499 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n501 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3152479486581231037247,18889465931478580854784,9457438459743693111741,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1)] [11953,12241] [0,3,17,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n498 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n500 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n502 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(11953,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,394039238528449095797,2361183241434822606848,1182117715585347287391,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(11953,1),(12241,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n503 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,197035714323391627757,1180591620717411303424,591107142970174883271,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(11953,1)] [12241] [0,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n502 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n504 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,197036102123696163773,1180591620717411303424,591108306371088491319,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(12241,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n505 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,98526099264696039413,590295810358705651712,295578297794088118239,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1)] [8191,8863,11953,12241] [0,0,29,3,3,0,17,3,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n496 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n501 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n503 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n504 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n506 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(8191,1),(8863,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,25824017596418637590331173,154742504910672534362390528,77472052789255912770993519,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(8191,1),(8863,1),(11953,1)] [] [3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n507 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(823,1),(3061,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,826334222068883133617793983,4951760157141521099596496896,2479002666206649400853381949,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(823,1),(3061,1),(8863,1),(15583,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n508 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(823,1),(3061,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,413192333371968850953137813,2475880078570760549798248448,1239577000115906552859413439,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(823,1),(3061,1),(8191,1),(8863,1),(15583,1)] [16381] [3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n507 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n509 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12913089029849761304894957,77371252455336267181195264,38739267089549283914684871,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8191,1),(8863,1)] [11953,15583] [3,3,0,17,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n506 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n508 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n510 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8191,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,807091602641087962599767,4835703278458516698824704,2421274807923263887799301,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8191,1),(11953,1)] [] [3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n511 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,403579562368090249515503,2417851639229258349412352,1210738687104270748546509,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8191,1)] [8863,11953] [3,3,0,17,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n509 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n510 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n512 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,3152730752828548112603,18889465931478580854784,9458192258485644337809,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1),(11953,1)] [] [3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n513 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1576497256726866231827,9444732965739290427392,4729491770180598695481,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1)] [11953] [3,3,17,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n512 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n514 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,98533952220862893737,590295810358705651712,295601856662588681211,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(11953,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n515 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,49271097835195977233,295147905179352825856,147813293505587931699,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1)] [4447,5503,6121,8191,8863,11953] [3,0,0,3,3,29,5,3,3,0,3,17,17,3,0,3,67,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n388 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n453 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n505 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n511 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n513 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n514 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n516 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(1531,1),(5503,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3384013987869624862824531136811,20282409603651670423947251286016,10152041963608874588473593410433,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(1531,1),(5503,1),(8863,1),(8893,1),(15583,1),(16381,1)] [] [3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n517 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(1531,1),(5503,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1692110284759178148549889172921,10141204801825835211973625643008,5076330854277534445649667518763,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(1531,1),(5503,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381] [3,5,5,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n516 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n518 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,105757223390393846383594087379,633825300114114700748351602688,317271670171181539150782262137,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n519 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,52881839740596788702034013169,316912650057057350374175801344,158645519221790366106102039507,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1),(8863,1),(8893,1)] [15583,16381] [3,5,5,0,5,37,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n517 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n518 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n520 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(1531,1),(4447,1),(5503,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1692197256725089594622814569369,10141204801825835211973625643008,5076591770175268783868443708107,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(1531,1),(4447,1),(5503,1),(8863,1),(15583,1),(16381,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n521 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(1531,1),(4447,1),(5503,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,846150279582150593343231435059,5070602400912917605986812821504,2538450838746451780029694305177,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(1531,1),(4447,1),(5503,1),(8191,1),(8863,1),(15583,1)] [16381] [3,5,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n520 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n522 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,52884557788944274695585618641,316912650057057350374175801344,158653673366832824086756855923,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8863,1),(16381,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n523 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,26443893098665683049358513051,158456325028528675187087900672,79331679295997049148075539153,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8191,1),(8863,1)] [8893,15583,16381] [3,0,5,0,37,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n519 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n521 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n522 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n524 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(1531,1),(5503,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,105762368796105843055669087769,633825300114114700748351602688,317287106388317529167007263307,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(1531,1),(5503,1),(8893,1),(15583,1),(16381,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n525 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(1531,1),(5503,1),(8191,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,52884412600506865299370337459,316912650057057350374175801344,158653237801520595898111012377,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(1531,1),(5503,1),(8191,1),(8893,1),(15583,1)] [16381] [3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n524 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n526 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3305286119726852696407036241,19807040628566084398385987584,9915858359180558089221108723,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8893,1),(16381,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n527 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1652743947663918590822906651,9903520314283042199192993792,4958231842991755772468719953,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1),(8893,1)] [15583,16381] [3,0,5,37,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n525 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n526 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n528 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,826464897701725623905258729,4951760157141521099596496896,2479394693105176871715776187,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8191,1)] [8863,8893] [5,0,37,3,0,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n523 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n527 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n529 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6456090799731020473938959,38685626227668133590597632,19368272399193061421816877,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8863,1),(8893,1)] [] [5,37,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n530 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3228408387091403131407461,19342813113834066795298816,9685225161274209394222383,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1),(8863,1)] [8893] [5,0,37,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n529 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n531 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,201775600984485238777061,1208925819614629174706176,605326802953455716331183,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8893,1)] [] [5,37,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n532 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,100899145122906314724119,604462909807314587353088,302697435368718944172357,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1),(5503,1)] [8191,8863,8893] [0,5,0,3,37,29,3,0,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n528 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n530 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n531 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n533 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(1531,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,26442413497800085244676510791,158456325028528675187087900672,79327240493400255734029532373,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(1531,1),(8863,1),(8893,1),(15583,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n534 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(1531,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,13222013855105335342112526701,79228162514264337593543950336,39666041565316006026337580103,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(1531,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381] [3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n533 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n535 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,413214448272880594982275589,2475880078570760549798248448,1239643344818641784946826767,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8191,1),(8863,1),(8893,1)] [15583] [37,3,0,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n534 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n536 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,206630456704093107599930231,1237940039285380274899124224,619891370112279322799790693,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(8191,1),(8863,1)] [8893] [0,37,3,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n535 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n537 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12914408458940305179971831,77371252455336267181195264,38743225376820915539915493,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8191,1),(8893,1)] [] [37,3,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n538 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6457930329124877671801949,38685626227668133590597632,19373790987374633015405847,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1),(8191,1)] [8863,8893] [0,37,3,0,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n536 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n537 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n539 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,50447374957011426563579,302231454903657293676544,151342124871034279690737,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8863,1),(8893,1)] [] [37,3,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n540 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,25226523831533769698441,151115727451828646838272,75679571494601309095323,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(4447,1),(8863,1)] [8893] [0,37,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n539 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n541 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1576658339511696396041,9444732965739290427392,4729975018535089188123,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8893,1)] [] [37,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n542 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,788417815788655557539,4722366482869645213696,2365253447365966672617,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(4447,1)] [5503,8191,8863,8893] [0,0,3,29,3,0,3,3,0,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n532 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n538 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n540 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n541 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n543 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,826557486106258138938797687,4951760157141521099596496896,2479672458318774416816393061,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1),(8863,1)] [] [5,37,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n544 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,25832835795039321277902173,154742504910672534362390528,77498507385117963833706519,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1),(8191,1)] [8863] [5,37,3,0,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n543 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n545 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,100910448798224653758857,604462909807314587353088,302731346394673961276571,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(5503,1),(8863,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n546 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,3153807324507303293603,18889465931478580854784,9461421973521909880809,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(5503,1)] [8191,8863] [0,5,3,29,3,0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n544 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n545 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n547 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(1531,1),(8191,1),(8863,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,12916227030420429320743883,77371252455336267181195264,38748681091261287962231649,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(1531,1),(8191,1),(8863,1),(11953,1)] [] [37,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n548 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6458653807481210244297347,38685626227668133590597632,19375961422443630732892041,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8191,1),(8863,1)] [11953] [37,17,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n547 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n549 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8191,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,403677635950181532420857,2417851639229258349412352,1211032907850544597262571,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8191,1),(11953,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n550 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,201855704013572744857313,1208925819614629174706176,605567112040718234571939,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1),(8191,1)] [8863,11953] [0,3,67,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n548 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n549 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n551 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,788506141799683829117,4722366482869645213696,2365518425399051487351,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1),(8863,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n552 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,24643597120445946143,147573952589676412928,73930791361337838429,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(1531,1)] [3061,4447,5503,8191,8863] [23,3,0,0,3,5,3,29,3,5,3,5,3,0,5,3,3,17,3,3,0,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n515 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n542 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n546 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n550 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n551 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n553 (hp : ∀ e ∈ ([(127,1),(191,1),(383,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,13229095114728001353937966717,79228162514264337593543950336,39687285344184004061813900151,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(383,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n554 (hp : ∀ e ∈ ([(127,1),(191,1),(383,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6615291349960128417964931743,39614081257132168796771975168,19845874049880385253894795229,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(383,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1)] [8893] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n553 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n555 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,413455866724546584118336543,2475880078570760549798248448,1240367600173639752355009629,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1),(8191,1),(8893,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n556 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,206751179503436259931883797,1237940039285380274899124224,620253538510308779795651391,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n554 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n555 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n557 (hp : ∀ e ∈ ([(127,1),(191,1),(383,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1615076927692345422285187,9671406556917033397649408,4845230783077036266855561,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(383,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n558 (hp : ∀ e ∈ ([(127,1),(191,1),(383,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,807629269925543696491873,4835703278458516698824704,2422887809776631089475619,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(383,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n557 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n559 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,50476848580704014664673,302231454903657293676544,151430545742112043994019,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(383,1),(487,1),(823,1),(5503,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
