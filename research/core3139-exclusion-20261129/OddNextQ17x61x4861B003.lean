import OddNextQ17x61x4861B002
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x61x4861n72 (hp : ∀ e ∈ ([(61,1),(9721,1),(16381,1),(71167,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,98389135028438237449,590295810358705651712,295167405085314712347,false⟩ := by
  apply witness_split_prime _ [(61,1),(9721,1),(16381,1),(71167,1),(142327,1)] [] [317,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n73 (hp : ∀ e ∈ ([(61,1),(9721,1),(16381,1),(17791,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,12298728289719762817,73786976294838206464,36896184869159288451,false⟩ := by
  apply witness_split_prime _ [(61,1),(9721,1),(16381,1),(17791,1),(71167,1)] [131071,142327] [0,317,0,7,19,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n71 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n72 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n74 (hp : ∀ e ∈ ([(139,1),(61,1),(9721,1),(16381,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,25187780321025580995043,151115727451828646838272,75563340963076742985129,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(9721,1),(16381,1),(131071,1),(142327,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n75 (hp : ∀ e ∈ ([(139,1),(61,1),(9721,1),(16381,1),(17791,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3148494661528495025419,18889465931478580854784,9445483984585485076257,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(9721,1),(16381,1),(17791,1),(131071,1)] [142327] [0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n74 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n76 (hp : ∀ e ∈ ([(139,1),(61,1),(9721,1),(16381,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,192168979568520733,1152921504606846976,576506938705562199,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(9721,1),(16381,1),(142327,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n77 (hp : ∀ e ∈ ([(139,1),(61,1),(9721,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,24021291220243189,144115188075855872,72063873660729567,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(9721,1),(16381,1),(17791,1)] [19441,31231,71167,131071,142327] [7,3,0,7,3,0,181,3,7,0,3,19,3,0,3,11,3,0,3,3,29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 19441 1 9721 (by decide) (by decide)]
    exact OddNextQ17x61x4861n60 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n69 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n73 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n75 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n76 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n78 (hp : ∀ e ∈ ([(139,1),(16381,1),(19441,1),(31231,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,12895701529404247483638673,77371252455336267181195264,38687104588212742450916019,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(19441,1),(31231,1),(71167,1),(131071,1)] [] [3,11,317,3,13,29,3,3,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n79 (hp : ∀ e ∈ ([(139,1),(16381,1),(19441,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,98387145359417777263,590295810358705651712,295161436078253331789,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(19441,1),(31231,1),(71167,1)] [131071] [0,3,317,3,3,13,3,29,7,3,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n78 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n80 (hp : ∀ e ∈ ([(139,2),(16381,1),(19441,1),(31231,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,25187270962485286723141,151115727451828646838272,75561812887455860169423,false⟩ := by
  apply witness_split_prime _ [(139,2),(16381,1),(19441,1),(31231,1),(131071,1)] [] [3,11,13,29,3,3,23,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n81 (hp : ∀ e ∈ ([(139,2),(16381,1),(19441,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,192165093441610171,1152921504606846976,576495280324830513,false⟩ := by
  apply witness_split_prime _ [(139,2),(16381,1),(19441,1),(31231,1)] [71167,131071] [7,3,0,7,3,59,3,29,181,3,7,3,0,3,17,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n79 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n80 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n82 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(19441,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,25187723521298040296563,151115727451828646838272,75563170563894120889689,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(19441,1),(71167,1),(131071,1)] [] [317,29,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n83 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(19441,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,192168546217683853,1152921504606846976,576505638653051559,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(19441,1),(71167,1)] [131071] [0,317,3,29,7,11,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n82 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n84 (hp : ∀ e ∈ ([(139,2),(61,1),(16381,1),(19441,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,49195463760737808271,295147905179352825856,147586391282213424813,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(16381,1),(19441,1),(131071,1)] [] [29,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n85 (hp : ∀ e ∈ ([(139,2),(61,1),(16381,1),(19441,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨19441,375334465753201,2251799813685248,1126003397259603,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(16381,1),(19441,1)] [31231,71167,131071] [7,3,0,59,3,181,3,7,0,3,11,3,0,3,3,29,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n81 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n83 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n84 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n86 (hp : ∀ e ∈ ([(139,1),(9721,1),(16381,1),(31231,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,6448182427207380782287513,38685626227668133590597632,19344547281622142346862539,false⟩ := by
  apply witness_split_prime _ [(139,1),(9721,1),(16381,1),(31231,1),(71167,1),(131071,1)] [] [317,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n87 (hp : ∀ e ∈ ([(139,1),(9721,1),(16381,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,49196103083118163303,295147905179352825856,147588309249354489909,false⟩ := by
  apply witness_split_prime _ [(139,1),(9721,1),(16381,1),(31231,1),(71167,1)] [131071] [0,317,3,7,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n86 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n88 (hp : ∀ e ∈ ([(139,2),(9721,1),(16381,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,96087488984408851,576460752303423488,288262466953226553,false⟩ := by
  apply witness_split_prime _ [(139,2),(9721,1),(16381,1),(31231,1)] [71167] [7,3,7,3,181,3,3,19,3,0,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n87 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n89 (hp : ∀ e ∈ ([(139,1),(61,1),(9721,1),(16381,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,96089215461247093,576460752303423488,288267646383741279,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(9721,1),(16381,1),(71167,1)] [] [19] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n90 (hp : ∀ e ∈ ([(139,2),(61,1),(9721,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,187676886044281,1125899906842624,563030658132843,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(9721,1),(16381,1)] [17791,19441,31231,71167] [3,7,3,181,3,0,3,19,0,3,0,3,0,31,3,29,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n77 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 19441 1 9721 (by decide) (by decide)]
    exact OddNextQ17x61x4861n85 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n88 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n89 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n91 (hp : ∀ e ∈ ([(19441,1),(31231,1),(71167,1),(131071,1),(142327,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,211281905451776112532116070759,1267650600228229401496703205376,633845716355328337596348212277,false⟩ := by
  apply witness_split_prime _ [(19441,1),(31231,1),(71167,1),(131071,1),(142327,1),(262111,1)] [] [3,281,11,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n92 (hp : ∀ e ∈ ([(8191,1),(19441,1),(31231,1),(71167,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,6602584735304882808239878279,39614081257132168796771975168,19807754205914648424719634837,false⟩ := by
  apply witness_split_prime _ [(8191,1),(19441,1),(31231,1),(71167,1),(131071,1),(142327,1)] [262111] [3,281,11,317,3,13,29,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n91 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n93 (hp : ∀ e ∈ ([(17791,1),(19441,1),(31231,1),(71167,1),(131071,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,26410423741753488923808392047,158456325028528675187087900672,79231271225260466771425176141,false⟩ := by
  apply witness_split_prime _ [(17791,1),(19441,1),(31231,1),(71167,1),(131071,1),(262111,1)] [] [3,11,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n94 (hp : ∀ e ∈ ([(8191,1),(17791,1),(19441,1),(31231,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,825328890694029734635000207,4951760157141521099596496896,2475986672082089203905000621,false⟩ := by
  apply witness_split_prime _ [(8191,1),(17791,1),(19441,1),(31231,1),(71167,1),(131071,1)] [142327,262111] [3,11,317,3,13,29,3,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n92 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n93 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n95 (hp : ∀ e ∈ ([(19441,1),(31231,1),(71167,1),(142327,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,1611965312325198652120729,9671406556917033397649408,4835895936975595956362187,false⟩ := by
  apply witness_split_prime _ [(19441,1),(31231,1),(71167,1),(142327,1),(262111,1)] [] [3,281,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
