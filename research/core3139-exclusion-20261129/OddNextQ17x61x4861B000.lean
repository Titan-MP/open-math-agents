import OddNextWitnessPrime
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x61x4861n0 (hp : ∀ e ∈ ([(17791,1),(19441,1),(31231,1),(1048573,1),(4553917,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4553917,51580866307749925237519801,309485009821345068724781056,154742598923249775712559403,false⟩ := by
  apply witness_split_prime _ [(17791,1),(19441,1),(31231,1),(1048573,1),(4553917,1)] [] [47,3,7,3,7,3,3,11,3,2383,3,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n1 (hp : ∀ e ∈ ([(16381,1),(17791,1),(19441,1),(31231,1),(1048573,1),(4554751,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4554751,845100913620154884725329729543,5070602400912917605986812821504,2535302740860464654175989188629,false⟩ := by
  apply witness_split_prime _ [(16381,1),(17791,1),(19441,1),(31231,1),(1048573,1),(4554751,1)] [] [47,3,17,3,7,3,3,11,3,2383,3,17,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n2 (hp : ∀ e ∈ ([(139,1),(16381,1),(17791,1),(19441,1),(31231,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,25790438817226568252978227,154742504910672534362390528,77371316451679704758934681,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(17791,1),(19441,1),(31231,1),(1048573,1)] [4553917,4554751] [7,3,47,3,5,3,7,3,3,7,3,11,3,13,3,2383,7,3,17,3,233,3,7,3,3,0,3,193,89,3,11,3,11,3,0,3,3571] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4553917 1 2276959 (by decide) (by decide)]
    exact OddNextQ17x61x4861n0 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4554751 15 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n1 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n3 (hp : ∀ e ∈ ([(17791,1),(19441,1),(31231,1),(524287,1),(4553917,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4553917,25790457749619039449808019,154742504910672534362390528,77371373248857118349424057,false⟩ := by
  apply witness_split_prime _ [(17791,1),(19441,1),(31231,1),(524287,1),(4553917,1)] [] [47,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n4 (hp : ∀ e ∈ ([(16381,1),(17791,1),(19441,1),(31231,1),(524287,1),(4554751,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4554751,422550859786748413365582508717,2535301200456458802993406410752,1267652579360245240096747526151,false⟩ := by
  apply witness_split_prime _ [(16381,1),(17791,1),(19441,1),(31231,1),(524287,1),(4554751,1)] [] [47,17,3,3,3,2383,17,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n5 (hp : ∀ e ∈ ([(139,1),(16381,1),(17791,1),(19441,1),(31231,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,12895231706488023046224913,77371252455336267181195264,38685695119464069138674739,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(17791,1),(19441,1),(31231,1),(524287,1)] [1048573,4553917,4554751] [3,7,3,47,0,3,5,3,97,3,7,3,7,3,13,3,47,3,7,3,3,233,3,7,3,11,3,0,89,11,11,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n2 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4553917 1 2276959 (by decide) (by decide)]
    exact OddNextQ17x61x4861n3 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4554751 15 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n4 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n6 (hp : ∀ e ∈ ([(139,1),(16381,1),(17791,1),(19441,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,24595749477839471599,147573952589676412928,73787248433518414797,false⟩ := by
  apply witness_split_prime _ [(139,1),(16381,1),(17791,1),(19441,1),(31231,1)] [524287] [0,3,7,3,97,3,3,7,3,13,3,47,3,7,19,3,233,23,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n5 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n7 (hp : ∀ e ∈ ([(16381,1),(19441,1),(142327,1),(499711,1),(1048573,1),(2277343,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,226855242619390536098371605381664993153,1361129467683753853853498429727072845824,680565727858171608295114816144994979459,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(142327,1),(499711,1),(1048573,1),(2277343,1),(4194271,1)] [] [3,47,7,5,3,3,7,3,313,3,3,2383,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n8 (hp : ∀ e ∈ ([(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(1048573,1),(2277343,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2277343,7089228022072521531620075261941875553,42535295865117307932921825928971026432,21267684066217564594860225785825626659,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(1048573,1),(2277343,1)] [4194271] [3,47,5,3,3,7,317,3,313,3,0,3,13,3,2383,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n7 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n9 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(1048573,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,7089229444793413325314988581077577057,42535295865117307932921825928971026432,21267688334380239975944965743232731171,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(1048573,1),(4194271,1)] [] [3,47,7,3,7,3,313,3,3,5,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n10 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(499711,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,221538472969085087244567856562062657,1329227995784915872903807060280344576,664615418907255261733703569686187971,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(499711,1),(1048573,1)] [2277343,4194271] [3,7,3,47,5,3,7,3,317,3,5,3,313,3,0,3,3,0,3,3,13,3,233,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 2277343 5 71167 (by decide) (by decide)]
    exact OddNextQ17x61x4861n8 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n9 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n11 (hp : ∀ e ∈ ([(16381,1),(19441,1),(142327,1),(499711,1),(524287,1),(2277343,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,113427729483013968507111048892863915307,680564733841876926926749214863536422912,340283188449041905521333146678591745921,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(142327,1),(499711,1),(524287,1),(2277343,1),(4194271,1)] [] [3,5,5,313,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n12 (hp : ∀ e ∈ ([(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(524287,1),(2277343,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2277343,3544617391453276115490761634009000907,21267647932558653966460912964485513216,10633852174359828346472284902027002721,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(524287,1),(2277343,1)] [4194271] [3,5,5,317,313,0,13,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n11 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n13 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(524287,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,3544618102814400420466118637622196683,21267647932558653966460912964485513216,10633854308443201261398355912866590049,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(524287,1),(4194271,1)] [] [3,5,313,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n14 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(499711,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,110769342122620659826442935125503083,664613997892457936451903530140172288,332308026367861979479328805376509249,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(499711,1),(524287,1)] [1048573,2277343,4194271] [3,7,3,0,3,5,53,3,317,3,5,3,313,13,3,0,5,3,0,3,7,3,13,3,3,233,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n10 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2277343 5 71167 (by decide) (by decide)]
    exact OddNextQ17x61x4861n12 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n13 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n15 (hp : ∀ e ∈ ([(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(2277343,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2277343,6760834030699361448006076126261,40564819207303340847894502572032,20282502092098084344018228378783,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(131071,1),(142327,1),(499711,1),(2277343,1)] [] [13] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n16 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(499711,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨499711,211276156232408318013688943509,1267650600228229401496703205376,633828468697224954041066830527,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(499711,1)] [524287,2277343] [0,3,7,53,3,3,5,3,3,13,3,5,3,0,7,3,13,19,3,233] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n14 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2277343 5 71167 (by decide) (by decide)]
    exact OddNextQ17x61x4861n15 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n17 (hp : ∀ e ∈ ([(16381,1),(142327,1),(1048573,1),(2277343,1),(4194271,1),(4743601,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4743601,110769313047755507979303786537754303,664613997892457936451903530140172288,332307939143266523937911359613262909,false⟩ := by
  apply witness_split_prime _ [(16381,1),(142327,1),(1048573,1),(2277343,1),(4194271,1),(4743601,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n18 (hp : ∀ e ∈ ([(16381,1),(142327,1),(1048573,1),(2277343,1),(2371801,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,55384668199534396248930021773338903,332306998946228968225951765070086144,166154004598603188746790065320016709,false⟩ := by
  apply witness_split_prime _ [(16381,1),(142327,1),(1048573,1),(2277343,1),(2371801,1),(4194271,1)] [4743601] [3,0,5,3,313] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4743601 1 2371801 (by decide) (by decide)]
    exact OddNextQ17x61x4861n17 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n19 (hp : ∀ e ∈ ([(16381,1),(131071,1),(142327,1),(1048573,1),(2277343,1),(4743601,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4743601,3461541858044547475915439561556703,20769187434139310514121985316880384,10384625574133642427746318684670109,false⟩ := by
  apply witness_split_prime _ [(16381,1),(131071,1),(142327,1),(1048573,1),(2277343,1),(4743601,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n20 (hp : ∀ e ∈ ([(16381,1),(131071,1),(142327,1),(1048573,1),(2277343,1),(2371801,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2371801,1730771293886630799665426216821303,10384593717069655257060992658440192,5192313881659892398996278650463909,false⟩ := by
  apply witness_split_prime _ [(16381,1),(131071,1),(142327,1),(1048573,1),(2277343,1),(2371801,1)] [4194271,4743601] [3,0,5,3,313,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n18 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4743601 1 2371801 (by decide) (by decide)]
    exact OddNextQ17x61x4861n19 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n21 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(142327,1),(1048573,1),(2277343,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,27692345775423840383743139391131203,166153499473114484112975882535043072,83077037326271521151229418173393609,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(142327,1),(1048573,1),(2277343,1),(4194271,1)] [] [3,5,3,313,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n22 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(1048573,1),(2277343,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2277343,865386011807672461540419544453603,5192296858534827628530496329220096,2596158035423017384621258633360809,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(1048573,1),(2277343,1)] [2371801,4194271] [3,5,3,313,0,13,3,3,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 2371801 1 1185901 (by decide) (by decide)]
    exact OddNextQ17x61x4861n20 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n21 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n23 (hp : ∀ e ∈ ([(16381,1),(71167,1),(142327,1),(1048573,1),(2371801,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,1730771641231147164852902202058807,10384593717069655257060992658440192,5192314923693441494558706606176421,false⟩ := by
  apply witness_split_prime _ [(16381,1),(71167,1),(142327,1),(1048573,1),(2371801,1),(4194271,1)] [] [3,3,313,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
