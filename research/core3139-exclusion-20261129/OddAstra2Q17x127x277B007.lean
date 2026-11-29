import OddAstra2Q17x127x277B006
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n245 (hp : ∀ e ∈ ([(139,1),(127,1),(991,1),(1087,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,1539273975188460079,9223372036854775808,4617821925565380237,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(991,1),(1087,1),(8863,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n246 (hp : ∀ e ∈ ([(139,1),(127,1),(991,1),(1087,1),(4567,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,769721257493233021,4611686018427387904,2309163772479699063,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(991,1),(1087,1),(4567,1),(8863,1)] [9133] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n245 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n247 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(991,1),(1087,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,48107739041769541,288230376151711744,144323217125308623,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(991,1),(1087,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n248 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(991,1),(1087,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,24056503252355359,144115188075855872,72169509757066077,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(991,1),(1087,1),(4567,1)] [7927,8191,8863,9133] [0,0,5,0,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n240 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n244 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n246 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n247 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n249 (hp : ∀ e ∈ ([(139,1),(127,1),(571,1),(1087,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6305371899828278611471,37778931862957161709568,18916115699484835834413,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(571,1),(1087,1),(7927,1),(8191,1),(8863,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n250 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(571,1),(1087,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,197065103943634567909,1180591620717411303424,591195311830903703727,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(571,1),(1087,1),(7927,1),(8191,1)] [8863] [5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n249 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n251 (hp : ∀ e ∈ ([(139,1),(127,1),(571,1),(1087,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,769792687074628081,4611686018427387904,2309378061223884243,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(571,1),(1087,1),(7927,1),(8863,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n252 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(571,1),(1087,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,24058735678627099,144115188075855872,72176207035881297,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(571,1),(1087,1),(7927,1)] [8191,8863] [0,5,3,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n250 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n251 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n253 (hp : ∀ e ∈ ([(139,1),(127,1),(571,1),(991,1),(1087,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,788270916201567314743,4722366482869645213696,2364812748604701944229,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(571,1),(991,1),(1087,1),(8191,1),(8863,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n254 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(571,1),(991,1),(1087,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,24636245491124240797,147573952589676412928,73908736473372722391,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(571,1),(991,1),(1087,1),(8191,1)] [8863] [5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n253 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n255 (hp : ∀ e ∈ ([(139,1),(127,1),(571,1),(991,1),(1087,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,96236224661404873,576460752303423488,288708673984214619,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(571,1),(991,1),(1087,1),(8863,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n256 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(571,1),(991,1),(1087,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1087,3007721339412067,18014398509481984,9023164018236201,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(571,1),(991,1),(1087,1)] [4447,4567,7927,8191,8863] [23,3,0,41,3,5,7,3,0,7,3,0,3,5,3,0,3,17,3,11,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n231 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n248 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n252 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n254 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n255 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n257 (hp : ∀ e ∈ ([(17,1),(127,1),(277,1),(991,1),(4447,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,12036610494032237,72057594037927936,36109831482096711,false⟩ := by
  apply witness_split_prime _ [(17,1),(127,1),(277,1),(991,1),(4447,1),(4567,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n258 (hp : ∀ e ∈ ([(17,1),(127,1),(277,1),(571,1),(991,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,1504905756972281,9007199254740992,4514717270916843,false⟩ := by
  apply witness_split_prime _ [(17,1),(127,1),(277,1),(571,1),(991,1),(4447,1)] [4567] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n257 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n259 (hp : ∀ e ∈ ([(139,1),(17,1),(127,1),(277,1),(991,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,376228661720369,2251799813685248,1128685985161107,false⟩ := by
  apply witness_split_prime _ [(139,1),(17,1),(127,1),(277,1),(991,1),(4567,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n260 (hp : ∀ e ∈ ([(139,1),(17,1),(127,1),(277,1),(571,1),(991,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨991,47038880193197,281474976710656,141116640579591,false⟩ := by
  apply witness_split_prime _ [(139,1),(17,1),(127,1),(277,1),(571,1),(991,1)] [1087,4447,4567] [3,23,3,7,3,7,3,0,3,5,3,5,3,17,0,3,19,3,11,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1087 6 17 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n256 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n258 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n259 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n261 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(3967,1),(4447,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,3080870016799473859,18446744073709551616,9242610050398421577,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(3967,1),(4447,1),(4567,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n262 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(1087,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,385193076328552567,2305843009213693952,1155579228985657701,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(1087,1),(3967,1),(4447,1)] [4567] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n261 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n263 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(1087,1),(3967,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,96298837943585983,576460752303423488,288896513830757949,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(1087,1),(3967,1),(4567,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n264 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(571,1),(1087,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,12039990467656579,72057594037927936,36119971402969737,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(571,1),(1087,1),(3967,1)] [4447,4567] [3,3,0,3,17,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n262 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n263 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n265 (hp : ∀ e ∈ ([(31,1),(127,1),(277,1),(1087,1),(4447,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,24075364386383587,144115188075855872,72226093159150761,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(277,1),(1087,1),(4447,1),(4567,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n266 (hp : ∀ e ∈ ([(31,1),(127,1),(277,1),(571,1),(1087,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3010079497399831,18014398509481984,9030238492199493,false⟩ := by
  apply witness_split_prime _ [(31,1),(127,1),(277,1),(571,1),(1087,1),(4447,1)] [4567] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n265 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n267 (hp : ∀ e ∈ ([(31,1),(139,1),(127,1),(277,1),(1087,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,752524319700319,4503599627370496,2257572959100957,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(127,1),(277,1),(1087,1),(4567,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n268 (hp : ∀ e ∈ ([(31,1),(139,1),(127,1),(277,1),(571,1),(1087,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1087,94086136752547,562949953421312,282258410257641,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(127,1),(277,1),(571,1),(1087,1)] [3967,4447,4567] [23,3,41,3,7,3,0,3,5,3,3,17,11,3,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n264 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n266 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n267 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n269 (hp : ∀ e ∈ ([(17,1),(127,1),(277,1),(3967,1),(4447,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,48182879747553869,288230376151711744,144548639242661607,false⟩ := by
  apply witness_split_prime _ [(17,1),(127,1),(277,1),(3967,1),(4447,1),(4567,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n270 (hp : ∀ e ∈ ([(17,1),(127,1),(277,1),(571,1),(3967,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,6024178746628697,36028797018963968,18072536239886091,false⟩ := by
  apply witness_split_prime _ [(17,1),(127,1),(277,1),(571,1),(3967,1),(4447,1)] [4567] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n269 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n271 (hp : ∀ e ∈ ([(139,1),(17,1),(127,1),(277,1),(3967,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,1506053583294353,9007199254740992,4518160749883059,false⟩ := by
  apply witness_split_prime _ [(139,1),(17,1),(127,1),(277,1),(3967,1),(4567,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n272 (hp : ∀ e ∈ ([(139,1),(17,1),(127,1),(277,1),(571,1),(3967,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3967,188297918997389,1125899906842624,564893756992167,false⟩ := by
  apply witness_split_prime _ [(139,1),(17,1),(127,1),(277,1),(571,1),(3967,1)] [4447,4567] [3,0,3,17,19,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n270 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n271 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n273 (hp : ∀ e ∈ ([(31,1),(139,1),(17,1),(127,1),(277,1),(571,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨571,1471448320877,8796093022208,4414344962631,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(17,1),(127,1),(277,1),(571,1)] [991,1087,3967] [3,23,3,7,3,3,5,5,3,17,0,3,3,11,3,0,3,0,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 991 5 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n260 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1087 6 17 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n268 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3967 7 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n272 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n274 (hp : ∀ e ∈ ([(11,1),(127,1),(277,1),(883,1),(991,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,1505835955235579,9007199254740992,4517507865706737,false⟩ := by
  apply witness_split_prime _ [(11,1),(127,1),(277,1),(883,1),(991,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n275 (hp : ∀ e ∈ ([(139,1),(11,1),(127,1),(277,1),(883,1),(991,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨991,47067955425623,281474976710656,141203866276869,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(127,1),(277,1),(883,1),(991,1)] [4447] [3,23,3,7,3,5,3,3,5,3,5,3,17,3,5,3,11,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n274 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n276 (hp : ∀ e ∈ ([(31,1),(139,1),(11,1),(127,1),(277,1),(883,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨883,1472357838743,8796093022208,4417073516229,false⟩ := by
  apply witness_split_prime _ [(31,1),(139,1),(11,1),(127,1),(277,1),(883,1)] [991] [3,23,5,3,3,5,5,3,3,5,3,11,3,3,0,3,29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 991 5 31 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n275 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n277 (hp : ∀ e ∈ ([(11,1),(127,1),(277,1),(991,1),(1087,1),(1663,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3082753165794118553,18446744073709551616,9248259497382355659,false⟩ := by
  apply witness_split_prime _ [(11,1),(127,1),(277,1),(991,1),(1087,1),(1663,1),(4447,1)] [] [3,3,3,37] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n278 (hp : ∀ e ∈ ([(139,1),(11,1),(127,1),(277,1),(991,1),(1087,1),(1663,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1663,96357699582950861,576460752303423488,289073098748852583,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(127,1),(277,1),(991,1),(1087,1),(1663,1)] [4447] [23,3,5,41,3,7,3,5,3,3,17,5,3,3,3,37,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n277 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n279 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(2287,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,385407341068777627,2305843009213693952,1156222023206332881,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(2287,1),(4447,1)] [] [17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
