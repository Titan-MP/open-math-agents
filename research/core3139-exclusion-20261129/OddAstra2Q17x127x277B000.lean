import OddNextWitnessPrime
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n0 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(7927,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,806274848113132017228709,4835703278458516698824704,2418824544339396051686127,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(7927,1),(8863,1),(8893,1),(16381,1)] [] [3,7,181,5,3,5,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n1 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(7927,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,403162034118470444607799,2417851639229258349412352,1209486102355411333823397,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(7927,1),(8191,1),(8863,1),(8893,1)] [16381] [3,7,5,3,5,3,0,3,83,3,53,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n0 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n2 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(4447,1),(7927,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,403182756050725073722711,2417851639229258349412352,1209548268152175221168133,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(4447,1),(7927,1),(8863,1),(16381,1)] [] [3,7,181,5,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n3 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(4447,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,201603684439990786817821,1208925819614629174706176,604811053319972360453463,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(4447,1),(7927,1),(8191,1),(8863,1)] [8893,16381] [3,5,0,83,0,3,53,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n1 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n2 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n4 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(7927,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25198931843319143492311,151115727451828646838272,75596795529957430476933,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(7927,1),(8893,1),(16381,1)] [] [3,7,181,5,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n5 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(7927,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12600235072866559083421,75557863725914323419136,37800705218599677250263,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(7927,1),(8191,1),(8893,1)] [16381] [3,5,0,83,53,3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n4 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n6 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(4447,1),(7927,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12600882706312856303869,75557863725914323419136,37802648118938568911607,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(4447,1),(7927,1),(16381,1)] [] [3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n7 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(4447,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6300825972004676514559,37778931862957161709568,18902477916014029543677,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(4447,1),(7927,1),(8191,1)] [8863,8893,16381] [3,0,83,0,3,53,5,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n3 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n5 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n6 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n8 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(7927,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,49220123808871986889,295147905179352825856,147660371426615960667,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(7927,1),(8863,1),(8893,1)] [] [3,5,5,83,53,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n9 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(4447,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,24612829256499912931,147573952589676412928,73838487769499738793,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(4447,1),(7927,1),(8863,1)] [8893] [3,5,83,0,3,53,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n8 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n10 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(7927,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1538302413974674531,9223372036854775808,4614907241924023593,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(7927,1),(8893,1)] [] [3,5,83,53,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n11 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(4447,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,769237696496725249,4611686018427387904,2307713089490175747,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(4447,1),(7927,1)] [8191,8863,8893] [0,3,83,0,3,53,5,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n7 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n9 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n10 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n12 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,100797070074443525807197,604462909807314587353088,302391210223330577421591,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(8863,1),(8893,1),(16381,1)] [] [3,7,181,5,5,3,19,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n13 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,50401611683033204315167,302231454903657293676544,151204835049099612945501,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(8191,1),(8863,1),(8893,1)] [16381] [3,5,5,0,53,3,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n12 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n14 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(4447,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,50404202251326926713663,302231454903657293676544,151212606753980780140989,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(4447,1),(8863,1),(16381,1)] [] [3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n15 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,25203639621550507094293,151115727451828646838272,75610918864651521282879,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(4447,1),(8191,1),(8863,1)] [8893,16381] [3,5,0,0,3,53,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n13 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n14 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n16 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(1663,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3150263839627762230463,18889465931478580854784,9450791518883286691389,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(1663,1),(8893,1),(16381,1)] [] [3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n17 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(1663,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1575228075843416179093,9444732965739290427392,4725684227530248537279,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(1663,1),(8191,1),(8893,1)] [16381] [3,5,0,53,3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n16 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n18 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(1663,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1575309040236664639477,9444732965739290427392,4725927120709993918431,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(1663,1),(4447,1),(16381,1)] [] [3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n19 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(1663,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,787702603539376110247,4722366482869645213696,2363107810618128330741,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(1663,1),(4447,1),(8191,1)] [8863,8893,16381] [3,0,0,3,53,3,5,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n15 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n17 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n18 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n20 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6153291622882823137,36893488147419103232,18459874868648469411,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(8863,1),(8893,1)] [] [3,5,5,53,3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n21 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3076991774087474923,18446744073709551616,9230975322262424769,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(4447,1),(8863,1)] [8893] [3,5,0,3,53,3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n20 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n22 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(1663,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,192312059070127723,1152921504606846976,576936177210383169,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(1663,1),(8893,1)] [] [3,5,53,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n23 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(991,1),(1663,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,96166842087581017,576460752303423488,288500526262743051,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(991,1),(1663,1),(4447,1)] [7927,8191,8863,8893] [0,3,0,3,53,0,3,3,5,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 7927 3 991 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n11 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n19 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n21 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n22 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n24 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(7927,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1613003016167854685540983,9671406556917033397649408,4839009048503564056622949,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(7927,1),(8863,1),(16381,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n25 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(1663,1),(7927,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,12602294376220100123107,75557863725914323419136,37806883128660300369321,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(1663,1),(7927,1),(8863,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n24 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n26 (hp : ∀ e ∈ ([(127,1),(373,1),(1663,1),(7927,1),(8191,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,806550742044496534354813,4835703278458516698824704,2419652226133489603064439,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(1663,1),(7927,1),(8191,1),(8863,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n27 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(1663,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6301531850046934870177,37778931862957161709568,18904595550140804610531,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(1663,1),(7927,1),(8191,1),(8863,1)] [16381,17791] [3,5,0,83,53,5,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n25 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n26 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n28 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(7927,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,50412031533171132561757,302231454903657293676544,151236094599513397685271,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(7927,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n29 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(1663,1),(7927,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,393866133613107044353,2361183241434822606848,1181598400839321133059,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(1663,1),(7927,1),(16381,1)] [17791] [3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n28 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n30 (hp : ∀ e ∈ ([(127,1),(277,1),(373,1),(1663,1),(7927,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,25207554501447087895327,151115727451828646838272,75622663504341263685981,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(373,1),(1663,1),(7927,1),(8191,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n31 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(1663,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,196945088848358451883,1180591620717411303424,590835266545075355649,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(1663,1),(7927,1),(8191,1)] [8863,16381,17791] [3,0,83,53,5,0,3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n27 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n29 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n30 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n32 (hp : ∀ e ∈ ([(139,1),(127,1),(373,1),(1663,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,769323873769617247,4611686018427387904,2307971621308851741,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(373,1),(1663,1),(7927,1),(8863,1)] [] [3,83,53,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n33 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(373,1),(1663,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,24044083609859413,144115188075855872,72132250829578239,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(373,1),(1663,1),(7927,1)] [8191,8863] [0,53,5,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n31 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n32 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n34 (hp : ∀ e ∈ ([(127,1),(373,1),(991,1),(1663,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201650812289938689715039,1208925819614629174706176,604952436869816069145117,false⟩ := by
  apply witness_split_prime _ [(127,1),(373,1),(991,1),(1663,1),(8863,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
