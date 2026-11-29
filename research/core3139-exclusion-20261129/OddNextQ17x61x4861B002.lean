import OddNextQ17x61x4861B001
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x61x4861n48 (hp : ∀ e ∈ ([(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,12895463404902669180610759,77371252455336267181195264,38686390214708007541832277,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(524287,1)] [] [5,7,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n49 (hp : ∀ e ∈ ([(61,1),(16381,1),(17791,1),(19441,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,24596191408336787257,147573952589676412928,73788574225010361771,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(17791,1),(19441,1),(71167,1)] [131071,142327,499711,524287] [0,3,0,317,3,5,3,29,3,7,0,3,47,7,3,19,11,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n39 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n45 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 499711 13 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n47 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n48 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n50 (hp : ∀ e ∈ ([(139,1),(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,432698409975168647364578133996469,2596148429267413814265248164610048,1298095229925505942093734401989407,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(1048573,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n51 (hp : ∀ e ∈ ([(139,1),(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,216349411314854802308310986587111,1298074214633706907132624082305024,649048233944564406924932959761333,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(524287,1)] [1048573] [3,0,53,3,13,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n50 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n52 (hp : ∀ e ∈ ([(139,1),(16381,1),(19441,1),(131071,1),(142327,1),(499711,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨499711,412654540957252043839177753,2475880078570760549798248448,1237963622871756131517533259,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(19441,1),(131071,1),(142327,1),(499711,1)] [524287] [0,3,3,7,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n51 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n53 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,26409893098623290143316777461,158456325028528675187087900672,79229679295869870429950332383,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(524287,1)] [] [3,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n54 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(19441,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,50372969573198057825803,302231454903657293676544,151118908719594173477409,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(19441,1),(131071,1),(142327,1)] [499711,524287] [3,0,281,3,11,3,29,3,7,3,19,3,0,3,23,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 499711 13 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n52 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n53 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n55 (hp : ∀ e ∈ ([(139,1),(16381,1),(17791,1),(19441,1),(131071,1),(499711,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,27043866425222071622862568327663,162259276829213363391578010288128,81131599275666214868587704982989,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(17791,1),(19441,1),(131071,1),(499711,1),(524287,1)] [] [7,47,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n56 (hp : ∀ e ∈ ([(139,1),(16381,1),(17791,1),(19441,1),(131071,1),(499711,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨499711,51582180037311761731384849,309485009821345068724781056,154746540111935285194154547,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(17791,1),(19441,1),(131071,1),(499711,1)] [524287] [0,3,47,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n55 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n57 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(17791,1),(19441,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,3301259832060023431532659213,19807040628566084398385987584,9903779496180070294597977639,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(17791,1),(19441,1),(131071,1),(524287,1)] [] [7,47,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n58 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(17791,1),(19441,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,6296665437174721920499,37778931862957161709568,18889996311524165761497,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(17791,1),(19441,1),(131071,1)] [142327,499711,524287] [3,0,11,3,29,3,0,3,47,3,19,3,0,3,23,3,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n54 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 499711 13 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n56 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n57 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n59 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(19441,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,384318190699682293,2305843009213693952,1152954572099046879,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(19441,1),(142327,1)] [] [3,281,29,3,3,3,3,23,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n60 (hp : ∀ e ∈ ([(139,1),(61,1),(16381,1),(17791,1),(19441,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨19441,48040111368454669,288230376151711744,144120334105364007,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(16381,1),(17791,1),(19441,1)] [31231,71167,131071,142327] [7,3,0,3,59,3,29,3,7,3,0,3,181,3,7,3,0,3,11,3,3,0,3,23,3,29,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n6 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n49 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n58 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n59 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n61 (hp : ∀ e ∈ ([(9721,1),(16381,1),(31231,1),(71167,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,3461616083369028346133906836598083,20769187434139310514121985316880384,10384848250107085038401720509794249,false⟩ := by
  apply witness_split_prime _ [(9721,1),(16381,1),(31231,1),(71167,1),(131071,1),(142327,1),(524287,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n62 (hp : ∀ e ∈ ([(9721,1),(16381,1),(31231,1),(71167,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,6602521297245646651803128509,39614081257132168796771975168,19807563891736939955409385527,false⟩ := by
  apply witness_split_prime _ [(9721,1),(16381,1),(31231,1),(71167,1),(131071,1),(142327,1)] [524287] [3,0,281,3,11,3,317,3,5,13,3,3,19,3,277] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n61 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n63 (hp : ∀ e ∈ ([(9721,1),(16381,1),(17791,1),(31231,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,825320960880910154659547797,4951760157141521099596496896,2475962882642730463978643391,false⟩ := by
  apply witness_split_prime _ [(9721,1),(16381,1),(17791,1),(31231,1),(71167,1),(131071,1)] [142327] [3,11,317,3,13,0,3,3,3,277] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n62 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n64 (hp : ∀ e ∈ ([(9721,1),(16381,1),(31231,1),(71167,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,50373624197920567110979,302231454903657293676544,151120872593761701332937,false⟩ := by
  apply witness_split_prime _ [(9721,1),(16381,1),(31231,1),(71167,1),(142327,1)] [] [3,281,317,3,13,3,3,277] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n65 (hp : ∀ e ∈ ([(9721,1),(16381,1),(17791,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,6296747265839965779307,37778931862957161709568,18890241797519897337921,false⟩ := by
  apply witness_split_prime _ [(9721,1),(16381,1),(17791,1),(31231,1),(71167,1)] [131071,142327] [0,3,317,3,3,13,0,3,7,3,19,3,277] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n63 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n64 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n66 (hp : ∀ e ∈ ([(139,1),(9721,1),(16381,1),(31231,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,12895730609933605246822753,77371252455336267181195264,38687191829800815740468259,false⟩ := by
  apply witness_split_prime _ [(139,1),(9721,1),(16381,1),(31231,1),(131071,1),(142327,1)] [] [3,281,11,13,3,3,277,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n67 (hp : ∀ e ∈ ([(139,1),(9721,1),(16381,1),(17791,1),(31231,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,1611977652036007018669849,9671406556917033397649408,4835932956108021056009547,false⟩ := by
  apply witness_split_prime _ [(139,1),(9721,1),(16381,1),(17791,1),(31231,1),(131071,1)] [142327] [3,11,13,0,3,3,3,277,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n66 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n68 (hp : ∀ e ∈ ([(139,1),(9721,1),(16381,1),(31231,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,98387367227942147743,590295810358705651712,295162101683826443229,false⟩ := by
  apply witness_split_prime _ [(139,1),(9721,1),(16381,1),(31231,1),(142327,1)] [] [3,281,13,3,3,3,23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n69 (hp : ∀ e ∈ ([(139,1),(9721,1),(16381,1),(17791,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,12298507313105164519,73786976294838206464,36895521939315493557,false⟩ := by
  apply witness_split_prime _ [(139,1),(9721,1),(16381,1),(17791,1),(31231,1)] [71167,131071,142327] [7,3,0,7,3,13,7,3,0,181,3,7,3,19,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n65 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n67 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n68 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n70 (hp : ∀ e ∈ ([(61,1),(9721,1),(16381,1),(71167,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,12895962317312428220677879,77371252455336267181195264,38687886951937284662033637,false⟩ := by
  apply witness_split_prime _ [(61,1),(9721,1),(16381,1),(71167,1),(131071,1),(142327,1)] [] [3,11,317,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n71 (hp : ∀ e ∈ ([(61,1),(9721,1),(16381,1),(17791,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,1612006615661859032187007,9671406556917033397649408,4836019846985577096561021,false⟩ := by
  apply witness_split_prime _ [(61,1),(9721,1),(16381,1),(17791,1),(71167,1),(131071,1)] [142327] [317,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n70 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
