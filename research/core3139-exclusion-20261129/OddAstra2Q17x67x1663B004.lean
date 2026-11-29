import OddAstra2Q17x67x1663B003
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n140 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,25792596549897514235992907,154742504910672534362390528,77377789649692542707978721,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(71167,1)] [94291,131071] [0,317,5,7,3,3,3,7,3,229,3,0,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n138 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n139 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n141 (hp : ∀ e ∈ ([(139,1),(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,26411508374959332422965451983,158456325028528675187087900672,79234525124877997268896355949,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1)] [] [17,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n142 (hp : ∀ e ∈ ([(139,1),(1663,1),(8893,1),(16381,1),(63463,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,201505354921831163437873,1208925819614629174706176,604516064765493490313619,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(8893,1),(16381,1),(63463,1),(94291,1)] [131071] [0,5,7,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n141 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n143 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,6602947120328730665774725049,39614081257132168796771975168,19808841360986191997324175147,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(131071,1)] [] [3,3,7,229,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n144 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,50376872995008283035719,302231454903657293676544,151130618985024849107157,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1)] [71143,71167,94291,131071] [3,0,5,3,7,0,3,5,3,3,3,229,0,7,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n136 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n140 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n142 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n143 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n145 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(71143,1),(71167,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,13522525278799544909744633670259,81129638414606681695789005144064,40567575836398634729233901010777,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(71143,1),(71167,1),(94291,1),(131071,1)] [] [3,11,17,317,5,3,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n146 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(71143,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,103169467531334505037305229,618970019642690137449562112,309508402594003515111915687,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(71143,1),(71167,1),(94291,1)] [131071] [0,17,317,5,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n145 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n147 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3380667172870599231712573305077,20282409603651670423947251286016,10142001518611797695137719915231,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(71167,1),(131071,1)] [] [317,5,5,3,7,229,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n148 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,25792640422905137152478987,154742504910672534362390528,77377921268715411457436961,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(71167,1)] [94291,131071] [0,317,5,7,3,3,3,3,229,3,0,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n146 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n147 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n149 (hp : ∀ e ∈ ([(139,1),(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,26411553300731192019538607503,158456325028528675187087900672,79234659902193576058615822509,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1)] [] [17,5,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n150 (hp : ∀ e ∈ ([(139,1),(1663,1),(7933,1),(16381,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,201505697680884345274993,1208925819614629174706176,604517093042653035824979,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(7933,1),(16381,1),(71143,1),(94291,1)] [131071] [0,5,7,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n149 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n151 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,6602958351890810252055695609,39614081257132168796771975168,19808875055672430756167086827,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(131071,1)] [] [5,3,7,229,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n152 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,50376958685680358371079,302231454903657293676544,151130876057041075113237,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1)] [71167,94291,131071] [0,5,7,3,3,3,3,3,0,7,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n148 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n150 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n151 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n153 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8893,1),(16381,1),(71167,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,1690339419259299620234724811009,10141204801825835211973625643008,5071018257777898860704174433027,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8893,1),(16381,1),(71167,1),(94291,1),(131071,1)] [] [17,317,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n154 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8893,1),(16381,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,12896364712707613585268479,77371252455336267181195264,38689094138122840755805437,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8893,1),(16381,1),(71167,1),(94291,1)] [131071] [0,317,7,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n153 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n155 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,422589336524158932960655502327,2535301200456458802993406410752,1267768009572476798881966506981,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(71167,1),(131071,1)] [] [317,3,3,7,229,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n156 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,3224125371166458888393737,19342813113834066795298816,9672376113499376665181211,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(71167,1)] [94291,131071] [0,317,7,3,3,3,3,3,3,0,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n154 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n155 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n157 (hp : ∀ e ∈ ([(139,1),(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3301490568339857619579675253,19807040628566084398385987584,9904471705019572858739025759,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(131071,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n158 (hp : ∀ e ∈ ([(139,1),(1663,1),(7933,1),(8893,1),(16381,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,25188566260575242575243,151115727451828646838272,75565698781725727725729,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(7933,1),(8893,1),(16381,1),(94291,1)] [131071] [0,7,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n157 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n159 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,825381395546504583325573859,4951760157141521099596496896,2476144186639513749976721577,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(131071,1)] [] [3,3,229,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n160 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6297208349264937196829,37778931862957161709568,18891625047794811590487,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1)] [17791,63463,71143,71167,94291,131071] [3,7,3,0,181,3,7,5,3,0,3,3,0,3,7,3,5,3,3,5,3,3,5,3,3,0,3,7,3,0,3,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n128 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n144 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n152 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n156 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n158 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n159 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n161 (hp : ∀ e ∈ ([(1663,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,3461739784389079287075419108067739,20769187434139310514121985316880384,10385219353167237861226257324203217,false⟩ := by
  apply witness_split_prime _ [(1663,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(262111,1)] [] [3,281,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n162 (hp : ∀ e ∈ ([(1663,1),(8191,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,108179780985654735743386419929659,649037107316853453566312041152512,324539342956964207230159259788977,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1)] [262111] [3,11,17,3,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n161 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n163 (hp : ∀ e ∈ ([(1663,1),(8191,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,13522567633096906445091850435747,81129638414606681695789005144064,40567702899290719335275551307241,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1)] [142327] [17,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n162 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n164 (hp : ∀ e ∈ ([(1663,1),(8191,1),(63463,1),(71143,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,825352526383828121730866629,4951760157141521099596496896,2476057579151484365192599887,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(63463,1),(71143,1),(94291,1),(142327,1)] [] [17,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n165 (hp : ∀ e ∈ ([(1663,1),(8191,1),(17791,1),(63463,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,103169790671444533459665757,618970019642690137449562112,309509372014333600378997271,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(17791,1),(63463,1),(71143,1),(94291,1)] [131071,142327] [0,17,5,5,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n163 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n164 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n166 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(262111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨262111,865444124438215376167702693093517,5192296858534827628530496329220096,2596332373314646128503108079280551,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(262111,1)] [] [3,11,19] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n167 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,27045232070662513767791709463277,162259276829213363391578010288128,81135696211987541303375128389831,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(131071,1),(142327,1)] [262111] [3,11,3,0,7,229,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 262111 5 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n166 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n168 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(17791,1),(63463,1),(71143,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3380677761557236381310519459141,20282409603651670423947251286016,10142033284671709143931558377423,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(17791,1),(63463,1),(71143,1),(131071,1)] [142327] [5,0,3,7,229,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n167 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n169 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,206340319908007978635943187,1237940039285380274899124224,619020959724023935907829561,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(63463,1),(71143,1),(142327,1)] [] [7,229,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n170 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8191,1),(17791,1),(63463,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,25792721208789407125226171,154742504910672534362390528,77378163626368221375678513,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8191,1),(17791,1),(63463,1),(71143,1)] [94291,131071,142327] [0,5,5,3,0,3,3,3,3,229,3,0,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n165 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n168 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n169 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n171 (hp : ∀ e ∈ ([(1663,1),(8191,1),(8893,1),(63463,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,13522662697741556653021877520409,81129638414606681695789005144064,40567988093224669959065632561227,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(8893,1),(63463,1),(94291,1),(131071,1),(142327,1)] [] [17,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n172 (hp : ∀ e ∈ ([(1663,1),(8191,1),(8893,1),(17791,1),(63463,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,1690344713620887353867588180497,10141204801825835211973625643008,5071034140862662061602764541491,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(8893,1),(17791,1),(63463,1),(94291,1),(131071,1)] [142327] [17,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n171 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n173 (hp : ∀ e ∈ ([(1663,1),(8191,1),(8893,1),(63463,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,103170515962658075798779879,618970019642690137449562112,309511547887974227396339637,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(8893,1),(63463,1),(94291,1),(142327,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n174 (hp : ∀ e ∈ ([(1663,1),(8191,1),(8893,1),(17791,1),(63463,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,12896405105789132255553007,77371252455336267181195264,38689215317367396766659021,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8191,1),(8893,1),(17791,1),(63463,1),(94291,1)] [131071,142327] [0,5,0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n172 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n173 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
