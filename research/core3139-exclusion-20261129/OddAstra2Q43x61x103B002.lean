import OddAstra2Q43x61x103B001
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n140 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,196937331793354953091,1180591620717411303424,590811995380064859273,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(8893,1)] [15583,16447] [3,5,5,3,0,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n138 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n139 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n141 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,201661301271458329400471,1208925819614629174706176,604983903814374988201413,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16447,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n142 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(4447,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3151149414894192901801,18889465931478580854784,9453448244682578705403,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(4447,1),(8863,1),(15583,1)] [16447] [3,5,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n141 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n143 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,6302320074388770225119,37778931862957161709568,18906960223166310675357,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16447,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n144 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,98479738500511579489,590295810358705651712,295439215501534738467,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(4447,1),(8863,1)] [8893,15583,16447] [3,5,0,3,3,0,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n140 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n142 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n143 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n145 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,12603836126203760706071,75557863725914323419136,37811508378611282118213,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16447,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n146 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,196946913384469295401,1180591620717411303424,590840740153407886203,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(8893,1),(15583,1)] [16447] [3,5,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n145 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n147 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,393895154556967943519,2361183241434822606848,1181685463670903830557,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16447,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n148 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6154985998731729889,36893488147419103232,18464957996195189667,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8893,1)] [15583,16447] [3,5,3,0,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n146 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n147 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n149 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,6302626701138887198909,37778931862957161709568,18907880103416661596727,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(15583,1),(16447,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n150 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,98484529834784094979,590295810358705651712,295453589504352284937,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1),(15583,1)] [16447] [3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n149 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n151 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,3077839057276509931,18446744073709551616,9233517171829529793,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(4447,1)] [8191,8863,8893,15583] [0,3,0,29,3,3,0,0,3,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n136 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n144 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n148 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n150 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n152 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8863,1),(15583,1),(16381,1),(16447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,13215883627409255336527338203,79228162514264337593543950336,39647650882227766009582014609,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8863,1),(15583,1),(16381,1),(16447,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n153 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(8863,1),(15583,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,103254894284182254610606487,618970019642690137449562112,309764682852546763831819461,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(8863,1),(15583,1),(16381,1),(16447,1)] [17791] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n152 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n154 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(8863,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,206510737048955956799873893,1237940039285380274899124224,619532211146867870399621679,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(8863,1),(15583,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n155 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(823,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1613455817537231071619497,9671406556917033397649408,4840367452611693214858491,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(823,1),(8863,1),(15583,1),(16381,1)] [16447,17791] [3,5,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n153 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n154 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n156 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8191,1),(8863,1),(15583,1),(16447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6608345204328747357395484233,39614081257132168796771975168,19825035612986242072186452699,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8191,1),(8863,1),(15583,1),(16447,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n157 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,51630598808481585221627357,309485009821345068724781056,154891796425444755664882071,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(15583,1),(16447,1)] [17791] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n156 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n158 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(8191,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,103261671886209525801096823,618970019642690137449562112,309785015658628577403290469,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(8191,1),(8863,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n159 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(823,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,806777156550116580650467,4835703278458516698824704,2420331469650349741951401,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(823,1),(8191,1),(8863,1),(15583,1)] [16381,16447,17791] [3,5,0,0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n155 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n157 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n158 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n160 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8863,1),(16381,1),(16447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,413022866363877773784817667,2475880078570760549798248448,1239068599091633321354453001,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8863,1),(16381,1),(16447,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n161 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,3226922512763701340907743,19342813113834066795298816,9680767538291104022723229,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(16381,1),(16447,1)] [17791] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n160 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n162 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6453874667447959376342077,38685626227668133590597632,19361624002343878129026231,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n163 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,50423729906990408257633,302231454903657293676544,151271189720971224772899,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(16381,1)] [16447,17791] [3,5,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n161 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n162 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n164 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(16447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,206524039947898348395790337,1237940039285380274899124224,619572119843695045187371011,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(16447,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n165 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,1613559752276874286269173,9671406556917033397649408,4840679256830622858807519,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(16447,1)] [17791] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n164 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n166 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(8191,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3227134326418792213638847,19342813113834066795298816,9681402979256376640916541,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(8191,1),(8863,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n167 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(487,1),(823,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,25213404045428144437963,151115727451828646838272,75640212136284433313889,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(487,1),(823,1),(8191,1),(8863,1)] [15583,16381,16447,17791] [3,5,0,3,0,0,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n159 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n163 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n165 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n166 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n168 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(15583,1),(16381,1),(16447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,413042961163529699674836137,2475880078570760549798248448,1239128883490589099024508411,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(15583,1),(16381,1),(16447,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n169 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(15583,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,3227079512210141546557373,19342813113834066795298816,9681238536630424639672119,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(15583,1),(16381,1),(16447,1)] [17791] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n168 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n170 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6454188667783008014618647,38685626227668133590597632,19362566003349024043855941,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(15583,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n171 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(277,1),(823,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,50426183172493851612163,302231454903657293676544,151278549517481554836489,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(277,1),(823,1),(15583,1),(16381,1)] [16447,17791] [3,3,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n169 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n170 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n172 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8191,1),(15583,1),(16447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,206534087961081238632353507,1237940039285380274899124224,619602263883243715897060521,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8191,1),(15583,1),(16447,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n173 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,1613638256792214724855103,9671406556917033397649408,4840914770376644174565309,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(15583,1),(16447,1)] [17791] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n172 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n174 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(277,1),(823,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25214630753061298977793,151115727451828646838272,75643892259183896933379,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(277,1),(823,1),(8191,1),(15583,1)] [16381,16447] [3,0,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n171 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n173 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n175 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(16381,1),(16447,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12908420848786431607626593,77371252455336267181195264,38725262546359294822879779,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(16381,1),(16447,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n176 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,100852706311130009187797,604462909807314587353088,302558118933390027563391,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(16381,1),(16447,1)] [17791] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n175 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n177 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1575919348328595632107,9444732965739290427392,4727758044985786896321,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(16381,1)] [16447] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n176 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n178 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,50429431499570594301767,302231454903657293676544,151288294498711782905301,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(16447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n179 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,788007776213877469177,4722366482869645213696,2364023328641632407531,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8191,1)] [8863,15583,16381,16447] [3,0,3,0,0,3,0,17,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n167 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n174 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n177 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n178 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n180 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3078183865880618293,18446744073709551616,9234551597641854879,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1)] [] [3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n181 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,96204099159306247,576460752303423488,288612297477918741,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(277,1),(487,1),(823,1)] [4111,4447,8191,8863] [3,23,3,0,5,3,29,3,7,3,5,3,3,5,3,0,13,3,0,3,3,5,3,17,5,3,17,3,11,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n104 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n151 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n179 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n180 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n182 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(8191,1),(8221,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6457938277508159176596473,38685626227668133590597632,19373814832524477529789419,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(8191,1),(8221,1),(8863,1),(8893,1)] [] [17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n183 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(4447,1),(8191,1),(8221,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3229332229852556376737267,19342813113834066795298816,9687996689557669130211801,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(4447,1),(8191,1),(8221,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n182 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n184 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(8191,1),(8221,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,201833341179031940868467,1208925819614629174706176,605500023537095822605401,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(8191,1),(8221,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n185 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(8191,1),(8221,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8221,100928018466564156194993,604462909807314587353088,302784055399692468584979,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(8191,1),(8221,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n183 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n184 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n186 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(4111,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3229361909601756766207043,19342813113834066795298816,9688085728805270298621129,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(4111,1),(8191,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n187 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(4111,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1614862522433263503803297,9671406556917033397649408,4844587567299790511409891,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(4111,1),(4447,1),(8191,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n186 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n188 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,100928946063374322942497,604462909807314587353088,302786838190122968827491,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1),(8191,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n189 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,50470147660387452392363,302231454903657293676544,151410442981162357177089,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1),(4447,1),(8191,1)] [8221,8863,8893] [0,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8221 1 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n185 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n187 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n188 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n190 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(8221,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,788418786168741200903,4722366482869645213696,2365256358506223602709,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(8221,1),(8863,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n191 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(487,1),(4447,1),(8221,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,394253721139367156237,2361183241434822606848,1182761163418101468711,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(487,1),(4447,1),(8221,1),(8863,1)] [8893] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n190 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n192 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(8221,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,24640866948972279437,147573952589676412928,73922600846916838311,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(8221,1),(8893,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n193 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(8221,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8221,12321818882500812623,73786976294838206464,36965456647502437869,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(4447,1),(8221,1)] [8863,8893] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n191 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n192 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n194 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,6161658852446276693,36893488147419103232,18484976557338830079,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1),(4447,1)] [8191,8221] [0,0,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n189 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8221 1 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n193 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n195 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,192595138405674041,1152921504606846976,577785415217022123,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(4111,1)] [4447] [3,3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n194 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n196 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(257,1),(277,1),(487,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,385197354677376091,2305843009213693952,1155592064032128273,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(257,1),(277,1),(487,1),(4447,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n197 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(257,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,12040124196122167,72057594037927936,36120372588366501,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(257,1),(277,1),(487,1)] [823,4111,4447] [7,3,23,3,7,3,5,7,3,5,3,3,13,3,0,7,3,5,3,3,5,3,17,0,3,5,3,3,11,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n181 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n195 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n196 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n198 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(1951,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,197237081688641981549,1180591620717411303424,591711245065925944647,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(1951,1),(4111,1),(4447,1)] [] [29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n199 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,6165044829035582513,36893488147419103232,18495134487106747539,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(4111,1)] [4447] [29,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n198 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n200 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(1951,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,12330316223298708163,73786976294838206464,36990948669896124489,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(1951,1),(4447,1)] [] [29,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n201 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(257,1),(277,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,385409029691594431,2305843009213693952,1156227089074783293,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(257,1),(277,1),(823,1),(1951,1)] [4111,4447] [23,3,47,3,5,3,3,0,5,3,3,17,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n199 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n200 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n202 (hp : ∀ e ∈ ([(61,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,6166818033319918439,36893488147419103232,18500454099959755317,false⟩ := by
  apply witness_split_prime _ [(61,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n203 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(191,1),(277,1),(823,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,192756399062619443,1152921504606846976,578269197187858329,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(191,1),(277,1),(823,1),(4111,1)] [4447] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n202 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n204 (hp : ∀ e ∈ ([(61,1),(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,385519881917591593,2305843009213693952,1156559645752774779,false⟩ := by
  apply witness_split_prime _ [(61,1),(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n205 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(191,1),(257,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,12050205438845341,72057594037927936,36150616316536023,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(191,1),(257,1),(277,1),(823,1)] [1951,4111,4447] [3,23,3,5,3,3,5,3,13,3,0,3,5,5,3,17,3,0,3,11,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n201 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n203 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n204 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n206 (hp : ∀ e ∈ ([(103,1),(127,1),(191,1),(277,1),(1951,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,24684592240498328189,147573952589676412928,74053776721494984567,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(191,1),(277,1),(1951,1),(4111,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n207 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,771566971313080193,4611686018427387904,2314700913939240579,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(4111,1)] [4447] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n206 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n208 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(257,1),(277,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,48234665927380591,288230376151711744,144703997782141773,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(257,1),(277,1),(1951,1)] [4111] [23,3,47,5,3,0,5,3,17,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n207 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n209 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(191,1),(257,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,1508105905469101,9007199254740992,4524317716407303,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(191,1),(257,1),(277,1)] [487,823,1951] [7,3,23,7,3,5,3,13,3,3,7,3,5,3,5,3,3,0,3,5,0,3,0,3,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n197 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n205 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n208 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
