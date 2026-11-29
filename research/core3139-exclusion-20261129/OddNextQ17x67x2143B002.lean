import OddNextQ17x67x2143B001
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x67x2143n52 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(4447,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,24610720454811648509,147573952589676412928,73832161364434945527,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(4447,1),(7933,1),(8191,1)] [8893,16381] [3,0,5,0,3,3,3,7,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n50 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n51 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n53 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(7933,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6008534572055081,36028797018963968,18025603716165243,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(7933,1),(8893,1)] [] [3,5,5,3,7,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n54 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(4447,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,3004605109853699,18014398509481984,9013815329561097,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(4447,1),(7933,1)] [8191,8893] [0,3,5,0,3,3,3,7,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n52 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n53 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n55 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(3967,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,49219105980098020439,295147905179352825856,147657317940294061317,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(3967,1),(8893,1),(16381,1)] [] [3,5,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n56 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(3967,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,24611055313044556829,147573952589676412928,73833165939133670487,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(3967,1),(8191,1),(8893,1)] [16381] [3,5,0,3,3,7,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n55 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n57 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(3967,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,24612320284886528381,147573952589676412928,73836960854659585143,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(3967,1),(4447,1),(16381,1)] [] [3,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n58 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(3967,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,12306911388407640191,73786976294838206464,36920734165222920573,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(3967,1),(4447,1),(8191,1)] [8893,16381] [3,0,0,3,3,3,3,7,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n56 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n57 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n59 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(3967,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3004645991093219,18014398509481984,9013937973279657,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(3967,1),(8893,1)] [] [3,5,3,3,7,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n60 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,1502491928752001,9007199254740992,4507475786256003,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(3967,1),(4447,1)] [7933,8191,8893] [0,0,0,3,5,3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddNextQ17x67x2143n54 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n58 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n59 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n61 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,196906948570631587607,1180591620717411303424,590720845711894762821,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(7933,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n62 (hp : ∀ e ∈ ([(139,1),(11,1),(2143,1),(3613,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1538422002772064003,9223372036854775808,4615266008316192009,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(2143,1),(3613,1),(7933,1),(16381,1)] [17791] [3,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n61 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n63 (hp : ∀ e ∈ ([(11,1),(2143,1),(3613,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,98459484509006979677,590295810358705651712,295378453527020939031,false⟩ := by
  apply witness_split_prime _ [(11,1),(2143,1),(3613,1),(7933,1),(8191,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n64 (hp : ∀ e ∈ ([(139,1),(11,1),(2143,1),(3613,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,769257958897868033,4611686018427387904,2307773876693604099,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(2143,1),(3613,1),(7933,1),(8191,1)] [16381,17791] [3,0,5,3,3,7,7,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n62 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n63 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n65 (hp : ∀ e ∈ ([(139,1),(11,1),(2143,1),(3613,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,93915023672063,562949953421312,281745071016189,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(2143,1),(3613,1),(7933,1)] [8191] [0,3,3,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n64 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n66 (hp : ∀ e ∈ ([(139,1),(11,1),(2143,1),(3613,1),(3967,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,769307964830048897,4611686018427387904,2307923894490146691,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(2143,1),(3613,1),(3967,1),(16381,1)] [] [3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n67 (hp : ∀ e ∈ ([(139,1),(11,1),(2143,1),(3613,1),(3967,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,384677464130573867,2305843009213693952,1154032392391721601,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(2143,1),(3613,1),(3967,1),(8191,1)] [16381] [3,0,3,3,3,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n66 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n68 (hp : ∀ e ∈ ([(139,1),(11,1),(2143,1),(3613,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,46963431098837,281474976710656,140890293296511,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(2143,1),(3613,1),(3967,1)] [4447,7933,8191] [3,0,0,5,5,3,3,7,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n60 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7933 1 3967 (by decide) (by decide)]
    exact OddNextQ17x67x2143n65 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n67 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n69 (hp : ∀ e ∈ ([(31,1),(11,1),(2143,1),(3613,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,384621196214529527,2305843009213693952,1153863588643588581,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(2143,1),(3613,1),(8893,1),(16381,1)] [] [3,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n70 (hp : ∀ e ∈ ([(31,1),(11,1),(2143,1),(3613,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,192322337964300797,1152921504606846976,576967013892902391,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(2143,1),(3613,1),(8191,1),(8893,1)] [16381] [3,5,0,3,7,7,59,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x67x2143n69 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n71 (hp : ∀ e ∈ ([(31,1),(11,1),(2143,1),(3613,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,96171982112588063,576460752303423488,288515946337764189,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(2143,1),(3613,1),(4447,1),(8191,1)] [8893] [0,3,3,7,59,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n70 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n72 (hp : ∀ e ∈ ([(31,1),(11,1),(2143,1),(3613,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,23479714072067,140737488355328,70439142216201,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(2143,1),(3613,1),(8893,1)] [] [7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n73 (hp : ∀ e ∈ ([(31,1),(11,1),(2143,1),(3613,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,11741177159393,70368744177664,35223531478179,false⟩ := by
  apply witness_split_prime _ [(31,1),(11,1),(2143,1),(3613,1),(4447,1)] [8191,8893] [0,0,5,3,3,7,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n71 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddNextQ17x67x2143n72 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n74 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(2143,1),(3613,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,3006050261670731,18014398509481984,9018150785012193,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(2143,1),(3613,1),(8191,1)] [] [3,7,3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n75 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(2143,1),(3613,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3613,366994293941,2199023255552,1100982881823,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(2143,1),(3613,1)] [3967,4447,8191] [3,0,5,5,3,3,0,3,5,0,3,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddNextQ17x67x2143n68 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddNextQ17x67x2143n73 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddNextQ17x67x2143n74 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x67x2143n76 (hp : ∀ e ∈ ([(2143,1),(7933,1),(8893,1),(16381,1),(17791,1),(18301,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨18301,806349848453325299899057,4835703278458516698824704,2419049545359975899697171,false⟩ := by
  apply witness_split_prime _ [(2143,1),(7933,1),(8893,1),(16381,1),(17791,1),(18301,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x67x2143n77 (hp : ∀ e ∈ ([(2143,1),(7933,1),(8893,1),(9151,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,403196954439450293392507,2417851639229258349412352,1209590863318350880177521,false⟩ := by
  apply witness_split_prime _ [(2143,1),(7933,1),(8893,1),(9151,1),(16381,1),(17791,1)] [18301] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 18301 1 9151 (by decide) (by decide)]
    exact OddNextQ17x67x2143n76 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
