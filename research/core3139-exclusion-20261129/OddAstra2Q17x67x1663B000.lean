import OddNextWitnessPrime
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n0 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(1048573,1),(33548287,1),(54493183,1),(67108351,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,3990874114187743310550861716384255779867333529973271,23945242826029513411849172299223580994042798784118784,11972622342563229931652585149152767339602000589919813,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(1048573,1),(33548287,1),(54493183,1),(67108351,1),(72871423,1)] [] [7,5,31,5,3,3,13,3,13,7,373] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n1 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(33548287,1),(54493183,1),(67108351,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨67108351,7794676111237719924321671274455858675645430710479,46768052394588893382517914646921056628989841375232,23384028333713159772965013823367576026936292131437,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(33548287,1),(54493183,1),(67108351,1)] [72871423] [3,7,31,5,3,3,3,13,0,3,3,13,3,7,373] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n0 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n2 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(33548287,1),(54493183,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,7794676120423547636526071040371723473327354938391,46768052394588893382517914646921056628989841375232,23384028361270642909578213121115170419982064815173,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(33548287,1),(54493183,1),(72871423,1)] [] [7,5,5,3,13,3,3,13,7,373] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n3 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1),(33548287,1),(54493183,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨54493183,15223977006617837893241718539831262617010545359,91343852333181432387730302044767688728495783936,45671931019853513679725155619493787851031636077,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1),(33548287,1),(54493183,1)] [67108351,72871423] [3,7,5,397,3,3,13,0,3,0,3,3,3,7,3,373] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 67108351 9 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n1 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n2 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n4 (hp : ∀ e ∈ ([(1663,1),(63463,1),(71143,1),(94291,1),(1048573,1),(33548287,1),(67108351,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,121791814801756343090585900154649020262211067031,730750818665451459101842416358141509827966271488,365375444405269029271757700463947060786633201093,false⟩ := by
  apply witness_split_prime _ [(1663,1),(63463,1),(71143,1),(94291,1),(1048573,1),(33548287,1),(67108351,1),(72871423,1)] [] [7,5,31,3,13,3,13,7,373,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n5 (hp : ∀ e ∈ ([(1663,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(33548287,1),(67108351,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨67108351,237874641548986562854053493799767449400016719,1427247692705959881058285969449495136382746624,713623924646959688562160481399302348200050157,false⟩ := by
  apply witness_split_prime _ [(1663,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(33548287,1),(67108351,1)] [72871423] [3,7,31,3,3,13,0,3,3,3,7,373,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n4 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n6 (hp : ∀ e ∈ ([(1663,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(33548287,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,237874641829315782848340060079408026801139351,1427247692705959881058285969449495136382746624,713623925487947348545020180238224080403418053,false⟩ := by
  apply witness_split_prime _ [(1663,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(33548287,1),(72871423,1)] [] [7,5,3,13,3,3,7,373,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n7 (hp : ∀ e ∈ ([(1663,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1),(33548287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨33548287,464598916198480540519370614334262502744399,2787593149816327892691964784081045188247552,1393796748595441621558111843002787508233197,false⟩ := by
  apply witness_split_prime _ [(1663,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1),(33548287,1)] [54493183,67108351,72871423] [31,3,7,397,3,5,3,13,3,0,3,3,0,3,7,3,5,3,7,3,373,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 54493183 15 1663 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n3 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 67108351 9 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n5 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n6 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n8 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(1048573,1),(54493183,1),(67108351,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,1948669059153733338758359429084724770895360187973,11692013098647223345629478661730264157247460343808,5846007177461200016275078287254174312686080563919,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(1048573,1),(54493183,1),(67108351,1),(72871423,1)] [] [7,5,31,5,13,3,7,373,1381] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n9 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(54493183,1),(67108351,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨67108351,3805994308388535309725748356297936194648263277,22835963083295358096932575511191922182123945984,11417982925165605929177245068893808583944789831,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(54493183,1),(67108351,1)] [72871423] [3,7,31,5,3,13,0,3,3,3,7,373,1381] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n8 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n10 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(54493183,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,3805994312873802881021423529384054757149758533,22835963083295358096932575511191922182123945984,11417982938621408643064270588152164271449275599,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(54493183,1),(72871423,1)] [] [7,5,5,13,3,3,7,373,1381] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n11 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1),(54493183,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨54493183,7433582744341217855003821548354344081092717,44601490397061246283071436545296723011960832,22300748233023653565011464645063032243278151,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1),(54493183,1)] [67108351,72871423] [3,7,5,3,13,0,3,0,3,3,3,7,3,373,3,1381] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 67108351 9 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n9 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n10 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n12 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(1048573,1),(67108351,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,59468661343798884758762425945423252189158853,356811923176489970264571492362373784095686656,178405984031396654276287277836269756567476559,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(1048573,1),(67108351,1),(72871423,1)] [] [7,5,31,13,3,7,373,1381,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n13 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(67108351,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨67108351,116149730781006758589857368334007354492397,696898287454081973172991196020261297061888,348449192343020275769572105002022063477191,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1),(67108351,1)] [72871423] [3,7,31,3,13,0,3,3,373,1381,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n12 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n14 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(72871423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨72871423,116149730917886264620266856670231266563013,696898287454081973172991196020261297061888,348449192753658793860800570010693799689039,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1),(72871423,1)] [] [7,13,3,3,373,1381,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n15 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,226854946312081738607035585256843488237,1361129467683753853853498429727072845824,680564838936245215821106755770530464711,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1)] [33548287,54493183,67108351,72871423] [47,3,31,3,7,3,5,3,3,5,3,0,3,71,3,0,1109,3,7,3,617,3,5,3,17,3,5,3,7,3,0,3,3,5,3,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 33548287 11 16381 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n7 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 54493183 15 1663 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n11 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 67108351 9 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n13 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 72871423 9 142327 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n14 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n16 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(16777183,1),(33548287,1),(33554167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨33554167,3897339480042765319683697490415057283962808615693,23384026197294446691258957323460528314494920687616,11692018440128295959051092471245171851888425847079,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(16777183,1),(33548287,1),(33554167,1)] [] [31,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n17 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(4194271,1),(16777183,1),(33548287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨33548287,487167449524181283956626357519787415061264171909,2923003274661805836407369665432566039311865085952,1461502348572543851869879072559362245183792515727,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(4194271,1),(16777183,1),(33548287,1)] [33554167] [31,5,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 33554167 3 4194271 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n16 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n18 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(16777183,1),(33554167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨33554167,1902997849713773424608494871600718491784536359,11417981541647679048466287755595961091061972992,5708993549141320273825484614802155475353609077,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(16777183,1),(33554167,1)] [] [31,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n19 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(4194271,1),(16777183,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16777183,237874738303497093979597121084949513103860367,1427247692705959881058285969449495136382746624,713624214910491281938791363254848539311581101,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(4194271,1),(16777183,1)] [33548287,33554167] [3,31,5,0,7,5,3,3,3,5,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 33548287 11 16381 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n17 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 33554167 3 4194271 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n18 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n20 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(33548287,1),(33554167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨33554167,121791866010711172499042700205227488919743501677,730750818665451459101842416358141509827966271488,365375598032133517497128100615682466759230505031,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(33548287,1),(33554167,1)] [] [31,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n21 (hp : ∀ e ∈ ([(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(4194271,1),(33548287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨33548287,15223983705052536699502399366149656022719964901,91343852333181432387730302044767688728495783936,45671951115157610098507198098448968068159894703,false⟩ := by
  apply witness_split_prime _ [(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(4194271,1),(33548287,1)] [33554167] [31,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 33554167 3 4194271 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n20 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n22 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(33554167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨33554167,59468686348172105380725354831435402230650951,356811923176489970264571492362373784095686656,178406059044516316142176064494306206691952853,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(33554167,1)] [] [31,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n23 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,7433586015061383124406584575149768907967663,44601490397061246283071436545296723011960832,22300758045184149373219753725449306723902989,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(3405823,1),(4194271,1)] [16777183,33548287,33554167] [3,47,3,31,7,3,0,5,3,7,5,3,0,3,313,3,5,3,1109,3,3,617,3,17,3,5,7,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 16777183 5 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n19 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 33548287 11 16381 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n21 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 33554167 3 4194271 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n22 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n24 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(3405823,1),(16777183,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16777183,7433587344303138162746225567619597692193967,44601490397061246283071436545296723011960832,22300762032909414488238676702858793076581901,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(3405823,1),(16777183,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n25 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1),(3405823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3405823,232299618355635710591684573278516185658063,1393796574908163946345982392040522594123776,696898855066907131775053719835548556974189,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1),(3405823,1)] [4194271,16777183] [3,47,3,5,3,5,3,0,313,3,5,0,3,71,3,1109,3,3,617,3,3,17,3,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n23 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16777183 5 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n24 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n26 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(4194271,1),(16777183,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16777183,116149808665545939201206290627631277459727,696898287454081973172991196020261297061888,348449425996637817603618871882893832379181,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(4194271,1),(16777183,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n27 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,3629681737144613838090866773896959910703,21778071482940061661655974875633165533184,10889045211433841514272600321690879732109,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1),(4194271,1)] [16777183] [3,47,3,7,3,5,3,0,313,3,5,3,1109,3,617,3,17,3,7,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16777183 5 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n26 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n28 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(16777183,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16777183,3629682386188630109270790971507148481327,21778071482940061661655974875633165533184,10889047158565890327812372914521445443981,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(16777183,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n29 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,113427581329218279022125179541676833103,680564733841876926926749214863536422912,340282743987654837066375538625030499309,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1)] [1048573,3405823,4194271,16777183] [3,7,3,47,3,0,3,5,3,0,5,3,313,3,13,3,0,3,71,3,11,3,1109,3,5,3,617,3,5,3,17,3,3,233,3,7,3,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n15 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3405823 11 1663 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n25 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n27 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16777183 5 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n28 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n30 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,14178467166001413585319843091951104849,85070591730234615865843651857942052864,42535401498004240755959529275853314547,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(3405823,1),(4194271,1)] [] [3,5,313,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n31 (hp : ∀ e ∈ ([(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(3405823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3405823,443077204576187680777292920248864049,2658455991569831745807614120560689152,1329231613728563042331878760746592147,false⟩ := by
  apply witness_split_prime _ [(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1),(3405823,1)] [4194271] [3,313,0,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n30 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n32 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,6923081703617701446137071439682769,41538374868278621028243970633760768,20769245110853104338411214319048307,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(4194271,1)] [] [3,313,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n33 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,216346354819437214773826510177969,1298074214633706907132624082305024,649039064458311644321479530533907,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1),(142327,1)] [524287,3405823,4194271] [0,3,7,3,3,5,3,313,3,13,3,0,3,7,3,11,17,3,5,3,7,3,5,3,19,3,233,3,3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n29 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3405823 11 1663 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n31 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n32 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n34 (hp : ∀ e ∈ ([(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,28357067526458410642799820816180362821,170141183460469231731687303715884105728,85071202579375231928399462448541088463,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1),(1048573,1)] [] [3,7,5,3,3,3,5,5,3,7,233,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
