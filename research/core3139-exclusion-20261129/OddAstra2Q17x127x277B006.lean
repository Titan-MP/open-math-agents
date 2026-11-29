import OddAstra2Q17x127x277B005
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n210 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4447,1),(4567,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,24625542676779908233,147573952589676412928,73876628030339724699,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4447,1),(4567,1),(8863,1)] [8893,9133] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n208 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n209 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n211 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,3077857002147169267,18446744073709551616,9233571006441507801,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(8893,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n212 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4567,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1539097003044577033,9223372036854775808,4617291009133731099,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4567,1),(8893,1)] [9133] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n211 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n213 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4447,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,1539101550494598193,9223372036854775808,4617304651483794579,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4447,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n214 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4447,1),(4567,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4567,769635035706649507,4611686018427387904,2308905107119948521,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4447,1),(4567,1)] [7927,8191,8863,8893,9133] [0,0,0,5,0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n191 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n206 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n210 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n212 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n213 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n215 (hp : ∀ e ∈ ([(127,1),(571,1),(1087,1),(7927,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,806766178733666249756107,4835703278458516698824704,2420298536200998749268321,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(1087,1),(7927,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n216 (hp : ∀ e ∈ ([(127,1),(571,1),(1087,1),(7927,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,403407714425704184833177,2417851639229258349412352,1210223143277112554499531,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(1087,1),(7927,1),(8191,1),(8863,1),(8893,1)] [16381] [3,0,83,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n215 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n217 (hp : ∀ e ∈ ([(127,1),(571,1),(1087,1),(4447,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,201726538406736366800083,1208925819614629174706176,605179615220209100400249,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(1087,1),(4447,1),(7927,1),(8191,1),(8863,1)] [8893] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n216 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n218 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(1087,1),(7927,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12607913448710375628883,75557863725914323419136,37823740346131126886649,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(1087,1),(7927,1),(8191,1),(8893,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n219 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(1087,1),(4447,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6304665591635560600657,37778931862957161709568,18913996774906681801971,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(1087,1),(4447,1),(7927,1),(8191,1)] [8863,8893] [0,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n217 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n218 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n220 (hp : ∀ e ∈ ([(127,1),(571,1),(1087,1),(7927,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,49250117742119910247,295147905179352825856,147750353226359730741,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(1087,1),(7927,1),(8863,1),(8893,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n221 (hp : ∀ e ∈ ([(127,1),(571,1),(1087,1),(4447,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,24627827909502669613,147573952589676412928,73883483728508008839,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(1087,1),(4447,1),(7927,1),(8863,1)] [8893] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n220 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n222 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(1087,1),(7927,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1539239830144106413,9223372036854775808,4617719490432319239,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(1087,1),(7927,1),(8893,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n223 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(1087,1),(4447,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,769706457286724527,4611686018427387904,2309119371860173581,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(1087,1),(4447,1),(7927,1)] [8191,8863,8893] [0,0,5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n219 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n221 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n222 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n224 (hp : ∀ e ∈ ([(127,1),(571,1),(991,1),(1087,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,50432325595543439784241,302231454903657293676544,151296976786630319352723,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(991,1),(1087,1),(8191,1),(8863,1),(8893,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n225 (hp : ∀ e ∈ ([(127,1),(571,1),(991,1),(1087,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,25218998304664531285339,151115727451828646838272,75656994913993593856017,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(991,1),(1087,1),(4447,1),(8191,1),(8863,1)] [8893] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n224 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n226 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(991,1),(1087,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1576187993903365995739,9444732965739290427392,4728563981710097987217,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(991,1),(1087,1),(8191,1),(8893,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n227 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(991,1),(1087,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,788182616539780567081,4722366482869645213696,2364547849619341701243,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(991,1),(1087,1),(4447,1),(8191,1)] [8863,8893] [0,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n225 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n226 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n228 (hp : ∀ e ∈ ([(127,1),(571,1),(991,1),(1087,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6157041337509881551,36893488147419103232,18471124012529644653,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(991,1),(1087,1),(8863,1),(8893,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n229 (hp : ∀ e ∈ ([(127,1),(571,1),(991,1),(1087,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3078866842224945829,18446744073709551616,9236600526674837487,false⟩ := by
  apply witness_split_prime _ [(127,1),(571,1),(991,1),(1087,1),(4447,1),(8863,1)] [8893] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n228 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n230 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(991,1),(1087,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,192429250873320229,1152921504606846976,577287752619960687,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(991,1),(1087,1),(8893,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n231 (hp : ∀ e ∈ ([(127,1),(277,1),(571,1),(991,1),(1087,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,96225444578168791,576460752303423488,288676333734506373,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(571,1),(991,1),(1087,1),(4447,1)] [4567,7927,8191,8863,8893] [0,0,5,0,0,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 4567 3 571 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n214 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n223 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n227 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n229 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n230 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n232 (hp : ∀ e ∈ ([(139,1),(127,1),(1087,1),(7927,1),(8863,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,201693332058935699717803,1208925819614629174706176,605079996176807099153409,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(1087,1),(7927,1),(8863,1),(9133,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n233 (hp : ∀ e ∈ ([(139,1),(127,1),(1087,1),(7927,1),(8191,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,100852822348741976459833,604462909807314587353088,302558467046225929379499,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(1087,1),(7927,1),(8191,1),(8863,1),(9133,1)] [16381] [3,0,83,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n232 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n234 (hp : ∀ e ∈ ([(139,1),(127,1),(1087,1),(4567,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,50431932515789401783867,302231454903657293676544,151295797547368205351601,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(1087,1),(4567,1),(7927,1),(8191,1),(8863,1)] [9133] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n233 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n235 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(1087,1),(7927,1),(8191,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,3152006294776207545907,18889465931478580854784,9456018884328622637721,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(1087,1),(7927,1),(8191,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n236 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,1576175708775094696393,9444732965739290427392,4728527126325284089179,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8191,1)] [8863,9133] [0,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n234 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n235 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n237 (hp : ∀ e ∈ ([(139,1),(127,1),(1087,1),(7927,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,12312638548253201863,73786976294838206464,36937915644759605589,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(1087,1),(7927,1),(8863,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n238 (hp : ∀ e ∈ ([(139,1),(127,1),(1087,1),(4567,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6156993348283408837,36893488147419103232,18470980044850226511,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(1087,1),(4567,1),(7927,1),(8863,1)] [9133] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n237 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n239 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(1087,1),(7927,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,384813367693347277,2305843009213693952,1154440103080041831,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(1087,1),(7927,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n240 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(1087,1),(4567,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,192427751040788023,1152921504606846976,577283253122364069,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(1087,1),(4567,1),(7927,1)] [8191,8863,9133] [0,0,5,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n236 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n238 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n239 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n241 (hp : ∀ e ∈ ([(139,1),(127,1),(991,1),(1087,1),(8191,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,12608193130768676507089,75557863725914323419136,37824579392306029521267,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(991,1),(1087,1),(8191,1),(8863,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n242 (hp : ∀ e ∈ ([(139,1),(127,1),(991,1),(1087,1),(4567,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6304786820127071675011,37778931862957161709568,18914360460381215025033,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(991,1),(1087,1),(4567,1),(8191,1),(8863,1)] [9133] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n241 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n243 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(991,1),(1087,1),(8191,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,394050490491134310331,2361183241434822606848,1182151471473402930993,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(991,1),(1087,1),(8191,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n244 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(991,1),(1087,1),(4567,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,197046818140042745569,1180591620717411303424,591140454420128236707,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(991,1),(1087,1),(4567,1),(8191,1)] [8863,9133] [0,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n242 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n243 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
