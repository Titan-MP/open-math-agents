import OddNextQ17x61x4861B003
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x61x4861n96 (hp : ∀ e ∈ ([(8191,1),(19441,1),(31231,1),(71167,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,50374108195595385769849,302231454903657293676544,151122324586786157309547,false⟩ := by
  apply witness_split_prime _ [(8191,1),(19441,1),(31231,1),(71167,1),(142327,1)] [262111] [3,281,317,3,13,29,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n95 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n97 (hp : ∀ e ∈ ([(17791,1),(19441,1),(31231,1),(71167,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,201497079764047645351057,1208925819614629174706176,604491239292142936053171,false⟩ := by
  apply witness_split_prime _ [(17791,1),(19441,1),(31231,1),(71167,1),(262111,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n98 (hp : ∀ e ∈ ([(8191,1),(17791,1),(19441,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,6296807765974393532017,37778931862957161709568,18890423297923180596051,false⟩ := by
  apply witness_split_prime _ [(8191,1),(17791,1),(19441,1),(31231,1),(71167,1)] [131071,142327,262111] [0,3,317,3,13,3,29,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n94 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n96 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n97 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n99 (hp : ∀ e ∈ ([(139,1),(19441,1),(31231,1),(131071,1),(142327,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,412665770059112786009866003,2475880078570760549798248448,1237997310177338358029598009,false⟩ := by
  apply witness_split_prime _ [(139,1),(19441,1),(31231,1),(131071,1),(142327,1),(262111,1)] [] [3,281,11,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n100 (hp : ∀ e ∈ ([(139,1),(8191,1),(19441,1),(31231,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,12895854514134060875761843,77371252455336267181195264,38687563542402182627285529,false⟩ := by
  apply witness_split_prime _ [(139,1),(8191,1),(19441,1),(31231,1),(131071,1),(142327,1)] [262111] [3,281,11,13,29,3,0,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n99 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n101 (hp : ∀ e ∈ ([(139,1),(17791,1),(19441,1),(31231,1),(131071,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,51583583684906416743847099,309485009821345068724781056,154750751054719250231541297,false⟩ := by
  apply witness_split_prime _ [(139,1),(17791,1),(19441,1),(31231,1),(131071,1),(262111,1)] [] [3,11,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n102 (hp : ∀ e ∈ ([(139,1),(8191,1),(17791,1),(19441,1),(31231,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,1611993140169883978729819,9671406556917033397649408,4835979420509651936189457,false⟩ := by
  apply witness_split_prime _ [(139,1),(8191,1),(17791,1),(19441,1),(31231,1),(131071,1)] [142327,262111] [3,11,13,29,0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n100 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n101 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n103 (hp : ∀ e ∈ ([(139,1),(8191,1),(19441,1),(31231,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,98388312549183731533,590295810358705651712,295164937647551194599,false⟩ := by
  apply witness_split_prime _ [(139,1),(8191,1),(19441,1),(31231,1),(142327,1)] [] [29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n104 (hp : ∀ e ∈ ([(139,1),(8191,1),(17791,1),(19441,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,12298625479090599589,73786976294838206464,36895876437271798767,false⟩ := by
  apply witness_split_prime _ [(139,1),(8191,1),(17791,1),(19441,1),(31231,1)] [71167,131071,142327] [7,3,0,7,3,59,3,29,7,3,0,3,7,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n98 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n102 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n103 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n105 (hp : ∀ e ∈ ([(61,1),(8191,1),(19441,1),(71167,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,12896086223739164653793749,77371252455336267181195264,38688258671217493961381247,false⟩ := by
  apply witness_split_prime _ [(61,1),(8191,1),(19441,1),(71167,1),(131071,1),(142327,1)] [] [317,29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n106 (hp : ∀ e ∈ ([(61,1),(8191,1),(17791,1),(19441,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,1612022104074023048020717,9671406556917033397649408,4836066312222069144062151,false⟩ := by
  apply witness_split_prime _ [(61,1),(8191,1),(17791,1),(19441,1),(71167,1),(131071,1)] [142327] [317,29,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n105 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n107 (hp : ∀ e ∈ ([(61,1),(8191,1),(19441,1),(71167,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,98390080366665125419,590295810358705651712,295170241099995376257,false⟩ := by
  apply witness_split_prime _ [(61,1),(8191,1),(19441,1),(71167,1),(142327,1)] [] [317,29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n108 (hp : ∀ e ∈ ([(61,1),(8191,1),(17791,1),(19441,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,12298846457828375827,73786976294838206464,36896539373485127481,false⟩ := by
  apply witness_split_prime _ [(61,1),(8191,1),(17791,1),(19441,1),(71167,1)] [131071,142327] [0,317,3,29,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n106 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n107 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n109 (hp : ∀ e ∈ ([(139,1),(61,1),(8191,1),(19441,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,25188022329165819647833,151115727451828646838272,75564066987497458943499,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(8191,1),(19441,1),(131071,1),(142327,1)] [] [29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n110 (hp : ∀ e ∈ ([(139,1),(61,1),(8191,1),(17791,1),(19441,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3148524912758570737489,18889465931478580854784,9445574738275712212467,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(8191,1),(17791,1),(19441,1),(131071,1)] [142327] [29,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n109 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n111 (hp : ∀ e ∈ ([(139,1),(61,1),(8191,1),(19441,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,192170825958189223,1152921504606846976,576512477874567669,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(8191,1),(19441,1),(142327,1)] [] [29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n112 (hp : ∀ e ∈ ([(139,1),(61,1),(8191,1),(17791,1),(19441,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨19441,24021522020573359,144115188075855872,72064566061720077,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(8191,1),(17791,1),(19441,1)] [31231,71167,131071,142327] [7,3,0,59,3,7,3,0,3,7,3,0,3,11,3,0,3,3,29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n104 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n108 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n110 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n111 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n113 (hp : ∀ e ∈ ([(8191,1),(9721,1),(31231,1),(71167,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,3301462178483553612411905599,19807040628566084398385987584,9904386535450660837235716797,false⟩ := by
  apply witness_split_prime _ [(8191,1),(9721,1),(31231,1),(71167,1),(131071,1),(142327,1)] [] [317,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n114 (hp : ∀ e ∈ ([(8191,1),(9721,1),(17791,1),(31231,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,412685671850041821428261767,2475880078570760549798248448,1238057015550125464284785301,false⟩ := by
  apply witness_split_prime _ [(8191,1),(9721,1),(17791,1),(31231,1),(71167,1),(131071,1)] [142327] [317,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n113 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n115 (hp : ∀ e ∈ ([(8191,1),(9721,1),(17791,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,3148565829588862688377,18889465931478580854784,9445697488766588065131,false⟩ := by
  apply witness_split_prime _ [(8191,1),(9721,1),(17791,1),(31231,1),(71167,1)] [131071] [0,3,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n114 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n116 (hp : ∀ e ∈ ([(139,1),(8191,1),(9721,1),(17791,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,6149629045946181709,36893488147419103232,18448887137838545127,false⟩ := by
  apply witness_split_prime _ [(139,1),(8191,1),(9721,1),(17791,1),(31231,1)] [71167] [7,3,7,7,3,3,19,3,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n115 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n117 (hp : ∀ e ∈ ([(61,1),(8191,1),(9721,1),(17791,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,6149739540998386987,36893488147419103232,18449218622995160961,false⟩ := by
  apply witness_split_prime _ [(61,1),(8191,1),(9721,1),(17791,1),(71167,1)] [] [19] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n118 (hp : ∀ e ∈ ([(139,1),(61,1),(8191,1),(9721,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12011378816007079,72057594037927936,36034136448021237,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(8191,1),(9721,1),(17791,1)] [19441,31231,71167] [7,3,7,3,0,3,19,3,7,0,3,3,0,3,29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 19441 1 9721 (by decide) (by decide)]
    exact OddNextQ17x61x4861n112 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n116 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n117 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n119 (hp : ∀ e ∈ ([(139,1),(8191,1),(19441,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,49196575766985593893,295147905179352825856,147589727300956781679,false⟩ := by
  apply witness_split_prime _ [(139,1),(8191,1),(19441,1),(31231,1),(71167,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
