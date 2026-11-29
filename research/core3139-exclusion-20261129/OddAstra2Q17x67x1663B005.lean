import OddAstra2Q17x67x1663B004
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n175 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,3380701527970450148812556010527,20282409603651670423947251286016,10142104583911350446437668031581,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1),(131071,1),(142327,1)] [] [7,229,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n176 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(17791,1),(63463,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,422590660128593159397192268391,2535301200456458802993406410752,1267771980385779478191576805173,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(17791,1),(63463,1),(131071,1)] [142327] [0,3,3,229,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n175 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n177 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,25792902533515805546707937,154742504910672534362390528,77378707600547416640123811,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1),(142327,1)] [] [229,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n178 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(17791,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,3224135469543935419712921,19342813113834066795298816,9672406408631806259138763,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(17791,1),(63463,1)] [71143,94291,131071,142327] [3,0,5,3,0,0,3,7,3,5,3,3,3,0,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n170 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n174 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n176 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n177 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n179 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(71143,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,13522685699686416000697799809369,81129638414606681695789005144064,40568057099059248002093399428107,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(71143,1),(94291,1),(131071,1),(142327,1)] [] [17,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n180 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(17791,1),(71143,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,1690347588884196442476933796177,10141204801825835211973625643008,5071042766652589327430801388531,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(17791,1),(71143,1),(94291,1),(131071,1)] [142327] [17,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n179 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n181 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(71143,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,103170691454909293441705639,618970019642690137449562112,309512074364727880325116917,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(71143,1),(94291,1),(142327,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n182 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(17791,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,12896427042474662148583087,77371252455336267181195264,38689281127423986445749261,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(17791,1),(71143,1),(94291,1)] [131071,142327] [0,5,0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n180 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n181 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n183 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,3380707278517651572095419869407,20282409603651670423947251286016,10142121835552954716286259608221,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1),(131071,1),(142327,1)] [] [7,229,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n184 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(17791,1),(71143,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,422591378952043808407045851431,2535301200456458802993406410752,1267774136856131425221137554293,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(17791,1),(71143,1),(131071,1)] [142327] [5,0,3,229,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n183 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n185 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,25792946407043904235837217,154742504910672534362390528,77378839221131712707511651,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1),(142327,1)] [] [229,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n186 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(17791,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,3224140953773480086419161,19342813113834066795298816,9672422861320440259257483,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(17791,1),(71143,1)] [94291,131071,142327] [0,5,3,0,3,3,3,3,3,0,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n182 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n184 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n185 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n187 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(8893,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,1690359472152021948669658767619,10141204801825835211973625643008,5071078416456065846008976302857,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(8893,1),(94291,1),(131071,1),(142327,1)] [] [17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n188 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(8893,1),(17791,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,211296418592794216759869168427,1267650600228229401496703205376,633889255778382650279607505281,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(8893,1),(17791,1),(94291,1),(131071,1)] [142327] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n187 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n189 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(8893,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,12896517705304925946011389,77371252455336267181195264,38689553115914777838034167,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(8893,1),(94291,1),(142327,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n190 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(8893,1),(17791,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,1612076039648695872922837,9671406556917033397649408,4836228118946087618768511,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(8893,1),(17791,1),(94291,1)] [131071,142327] [0,0,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n188 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n189 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n191 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,422594349800507083348250269157,2535301200456458802993406410752,1267783049401521250044750807471,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(131071,1),(142327,1)] [] [229,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n192 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(17791,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,52824664872447402951293293181,316912650057057350374175801344,158473994617342208853879879543,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(17791,1),(131071,1)] [142327] [0,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n191 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n193 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,3224163619721426428029467,19342813113834066795298816,9672490859164279284088401,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(142327,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n194 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,403023284116604000513411,2417851639229258349412352,1209069852349812001540233,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(17791,1)] [63463,71143,94291,131071,142327] [7,3,0,7,3,0,3,0,3,3,7,3,3,0,3,3,5,3,3,5,3,3,5,3,3,0,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n178 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n186 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n190 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n192 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n193 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n195 (hp : ∀ e ∈ ([(1663,1),(8191,1),(63463,1),(71143,1),(71167,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,54092550769749173232412552411939,324518553658426726783156020576256,162277652309247519697237657235817,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(63463,1),(71143,1),(71167,1),(94291,1),(131071,1)] [] [317,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n196 (hp : ∀ e ∈ ([(1663,1),(8191,1),(63463,1),(71143,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,412696559648962571678041309,2475880078570760549798248448,1238089678946887715034123927,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(63463,1),(71143,1),(71167,1),(94291,1)] [131071] [0,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n195 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n197 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,13523281111615077373319416466117,81129638414606681695789005144064,40569843334845232119958249398351,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(71167,1),(131071,1)] [] [317,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n198 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,103175234122079463598503227,618970019642690137449562112,309525702366238390795509681,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(71167,1)] [94291,131071] [0,5,3,3,3,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n196 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n197 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n199 (hp : ∀ e ∈ ([(139,1),(1663,1),(8191,1),(63463,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,806059294212286557860353,4835703278458516698824704,2418177882636859673581059,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(8191,1),(63463,1),(71143,1),(94291,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n200 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,201516960711692855399159,1208925819614629174706176,604550882135078566197477,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1)] [71167,94291] [3,3,0,7,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n198 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n199 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n201 (hp : ∀ e ∈ ([(1663,1),(8191,1),(8893,1),(63463,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,51587795074121475759144559,309485009821345068724781056,154763385222364427277433677,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(8893,1),(63463,1),(71167,1),(94291,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n202 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,12897085546682775111837977,77371252455336267181195264,38691256640048325335513931,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1),(71167,1)] [94291] [3,3,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n201 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n203 (hp : ∀ e ∈ ([(139,1),(1663,1),(8191,1),(8893,1),(63463,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,100758828042532144540603,604462909807314587353088,302276484127596433621809,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(8191,1),(8893,1),(63463,1),(94291,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n204 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,25189974159215728364909,151115727451828646838272,75569922477647185094727,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(8191,1),(8893,1),(63463,1)] [71143,71167,94291] [3,0,7,5,3,3,0,7,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n200 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n202 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n203 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n205 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(71143,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,51587882824562659835209519,309485009821345068724781056,154763648473687979505628557,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(71143,1),(71167,1),(94291,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n206 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,12897107484525729712224857,77371252455336267181195264,38691322453577189136674571,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1),(71167,1)] [94291] [3,3,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n205 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n207 (hp : ∀ e ∈ ([(139,1),(1663,1),(7933,1),(8191,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,100758999432520827308923,604462909807314587353088,302276998297562481926769,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(7933,1),(8191,1),(71143,1),(94291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n208 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,25190017007167316733869,151115727451828646838272,75570051021501950201607,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(71143,1)] [71167,94291] [3,3,0,7,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n206 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n207 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n209 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8191,1),(8893,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,6448575994248706603805269,38685626227668133590597632,19345727982746119811415807,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8191,1),(8893,1),(71167,1),(94291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
