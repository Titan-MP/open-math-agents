import OddNextWitnessPrime
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n0 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(16381,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,26415934358636961142237351817,158456325028528675187087900672,79247803075910883426712055451,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(16381,1),(71143,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8221,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3302038208275705205542594067,19807040628566084398385987584,9906114624827115616627782201,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8221,1),(8863,1),(8893,1),(15583,1),(16381,1)] [71143] [3,7,3,181,3,5,3,5,3,0,5,3,7,41,3,13,5,3,3,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n0 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n2 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8191,1),(8221,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1651119892801800948574530737,9903520314283042199192993792,4953359678405402845723592211,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8191,1),(8221,1),(8863,1),(8893,1),(15583,1)] [16381] [3,7,5,5,3,5,3,41,3,0,3,5,3,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n3 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103195315884635078938538363,618970019642690137449562112,309585947653905236815615089,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(8893,1),(16381,1)] [] [3,7,181,5,3,5,3,41,3,5,3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n4 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8191,1),(8221,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,51600807790186553420765993,309485009821345068724781056,154802423370559660262297979,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8191,1),(8221,1),(8863,1),(8893,1)] [15583,16381] [3,7,5,3,5,3,41,3,0,3,3,5,0,3,17,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n2 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n3 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n5 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8221,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1651204757922192853822997393,9903520314283042199192993792,4953614273766578561468992179,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8221,1),(8863,1),(15583,1),(16381,1)] [] [3,7,181,5,5,3,41,3,3,5,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n6 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8191,1),(8221,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,825652778959812078973455323,4951760157141521099596496896,2476958336879436236920365969,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8191,1),(8221,1),(8863,1),(15583,1)] [16381] [3,7,5,5,3,41,3,0,3,3,5,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n5 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n7 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(8221,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51603459995386505795533577,309485009821345068724781056,154810379986159517386600731,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(8221,1),(8863,1),(16381,1)] [] [3,7,181,5,3,41,3,3,5,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n8 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(8191,1),(8221,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,25803305098724795126745347,154742504910672534362390528,77409915296174385380236041,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(8191,1),(8221,1),(8863,1)] [8893,15583,16381] [3,7,5,3,41,3,0,3,0,3,5,3,5,0,3,17,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n4 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n6 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n7 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n9 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8221,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103200336645872767904242193,618970019642690137449562112,309601009937618303712726579,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8221,1),(8893,1),(15583,1),(16381,1)] [] [3,7,181,5,5,3,41,3,5,3,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n10 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8191,1),(8221,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,51603318324054932049548123,309485009821345068724781056,154809954972164796148644369,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8191,1),(8221,1),(8893,1),(15583,1)] [16381] [3,7,5,5,3,41,3,0,3,5,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n9 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n11 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3225217477157160878480777,19342813113834066795298816,9675652431471482635442331,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(8893,1),(16381,1)] [] [3,7,181,5,3,41,3,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n12 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8221,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1612707182430517352764547,9671406556917033397649408,4838121547291552058293641,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8221,1),(8893,1)] [15583,16381] [3,7,5,3,41,3,0,3,3,5,0,3,3,5,17,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n10 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n11 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n13 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(8221,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51605970658292612039825147,309485009821345068724781056,154817911974877836119475441,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(8221,1),(15583,1),(16381,1)] [] [3,7,181,5,41,3,3,5,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n14 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(8191,1),(8221,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25804560506811231623112617,154742504910672534362390528,77413681520433694869337851,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(8191,1),(8221,1),(15583,1)] [16381] [3,7,5,41,3,0,3,3,5,5,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n13 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n15 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8221,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1612790073194410708040483,9671406556917033397649408,4838370219583232124121449,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8221,1),(16381,1)] [] [3,7,181,41,3,3,5,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n16 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8191,1),(8221,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8221,806444264058080587849313,4835703278458516698824704,2419332792174241763547939,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8191,1),(8221,1)] [8863,8893,15583,16381] [3,41,0,0,3,3,5,0,3,0,3,17,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n8 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n12 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n14 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n15 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n17 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,13209357809945641296032026649,79228162514264337593543950336,39628073429836923888096079947,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1),(32887,1)] [] [3,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n18 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1651219933611656015081572097,9903520314283042199192993792,4953659800834968045244716291,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(8863,1),(8893,1),(15583,1),(16381,1)] [32887] [3,7,181,5,5,3,5,3,3,0,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n17 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n19 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,6605082096408323536768105139,39614081257132168796771975168,19815246289224970610304315417,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1),(32887,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n20 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,825660367267753764698929067,4951760157141521099596496896,2476981101803261294096787201,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381,32887] [3,7,5,5,3,5,3,0,3,3,0,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n18 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n19 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n21 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,412818921481327556386292561,2475880078570760549798248448,1238456764443982669158877683,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1),(32887,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n22 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51603934266115412907959033,309485009821345068724781056,154811802798346238723877099,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(8893,1),(16381,1)] [32887] [3,7,181,5,3,5,3,3,0,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n21 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n23 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,206422061281579513726886171,1237940039285380274899124224,619266183844738541180658513,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(32887,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n24 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,25803542248565493384353363,154742504910672534362390528,77410626745696480153060089,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(8191,1),(8863,1),(8893,1)] [15583,16381,32887] [3,7,5,3,5,3,0,3,3,0,3,5,0,3,17,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n20 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n22 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n23 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n25 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,6605421587858795327049861971,39614081257132168796771975168,19816264763576385981149585913,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1),(32887,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n26 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(4447,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,825702804989433745537810763,4951760157141521099596496896,2477108414968301236613432289,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(4447,1),(8863,1),(15583,1),(16381,1)] [32887] [3,7,181,5,5,3,3,5,3,0,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n25 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n27 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,3302912412316182926797229681,19807040628566084398385987584,9908737236948548780391689043,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1),(32887,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n28 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(4447,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,412876605559395141303962393,2475880078570760549798248448,1238629816678185423911887179,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(4447,1),(8191,1),(8863,1),(15583,1)] [16381,32887] [3,7,5,5,3,0,3,3,5,3,0,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n26 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n27 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n29 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,206432671070219683262098619,1237940039285380274899124224,619298013210659049786295857,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1),(32887,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n30 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(4447,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25804868512472196244427507,154742504910672534362390528,77414605537416588733282521,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(4447,1),(8863,1),(16381,1)] [32887] [3,7,181,5,3,3,5,3,0,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n29 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n31 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12903221902549280229418577,77371252455336267181195264,38709665707647840688255731,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(4447,1),(8191,1),(8863,1)] [8893,15583,16381] [3,5,0,0,3,3,3,5,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n24 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n28 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n30 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n32 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,412839006358450032607567571,2475880078570760549798248448,1238517019075350097822702713,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1),(32887,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n33 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51606444952096210783887563,309485009821345068724781056,154819334856288632351662689,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(8893,1),(15583,1),(16381,1)] [32887] [3,7,181,5,5,3,3,0,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n32 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n34 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,206432104333194812104791281,1237940039285380274899124224,619296312999584436314373843,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1),(32887,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n35 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(8191,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25804797668189980009207193,154742504910672534362390528,77414393004569940027621579,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(8191,1),(8893,1),(15583,1)] [16381,32887] [3,7,5,5,3,0,3,3,0,5,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n33 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n34 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n36 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16381,1),(32887,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨32887,12902046852118665589417019,77371252455336267181195264,38706140556355996768251057,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16381,1),(32887,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n37 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1612804895826917451822707,9671406556917033397649408,4838414687480752355468121,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8893,1),(16381,1)] [32887] [3,7,181,5,3,3,0,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 32887 3 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n36 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n38 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,806451675826767648365777,4835703278458516698824704,2419355027480302945097331,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8191,1),(8893,1)] [15583,16381] [3,5,0,3,3,5,0,3,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n35 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n37 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n39 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25806123996623394732480377,154742504910672534362390528,77418371989870184197441131,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1),(15583,1),(16381,1)] [] [3,7,181,5,3,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n40 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,12903849682946231991560147,77371252455336267181195264,38711549048838695974680441,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1),(8191,1),(15583,1)] [16381] [3,0,3,3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n39 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n41 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,806493126250118284971953,4835703278458516698824704,2419479378750354854915859,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(4447,1),(16381,1)] [] [3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n42 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,403271179849503624455483,2417851639229258349412352,1209813539548510873366449,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(4447,1),(8191,1)] [8221,8863,8893,15583,16381] [3,0,0,3,0,3,3,5,0,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8221 1 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n16 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n31 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n38 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n40 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n41 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n43 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8221,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,201577327896691606467407,1208925819614629174706176,604731983690074819402221,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8221,1),(8863,1),(8893,1),(15583,1)] [] [3,7,5,5,3,5,3,41,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n44 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6299695738027902993623,37778931862957161709568,18899087214083708980869,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(8893,1)] [15583] [3,7,5,5,41,3,3,5,0,3,17,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n43 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n45 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8221,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,100799997431304123913253,604462909807314587353088,302399992293912371739759,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8221,1),(8863,1),(15583,1)] [] [3,5,5,41,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n46 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(8221,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3150202063084457957117,18889465931478580854784,9450606189253373871351,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(8221,1),(8863,1)] [8893,15583] [3,5,41,0,3,3,5,0,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n44 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n45 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n47 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8221,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6300002237096194854053,37778931862957161709568,18900006711288584562159,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8221,1),(8893,1),(15583,1)] [] [3,5,5,41,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n48 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,196887703873827048317,1180591620717411303424,590663111621481144951,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(8893,1)] [15583] [3,5,41,3,5,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n47 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n49 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(8221,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3150355329851206400087,18889465931478580854784,9451065989553619200261,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(8221,1),(15583,1)] [] [3,41,3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n50 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8221,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8221,98454921750467658143,590295810358705651712,295364765251402974429,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8221,1)] [8863,8893,15583] [3,41,0,3,3,0,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n46 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n48 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n49 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n51 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,100800923851514316286037,604462909807314587353088,302402771554542948858111,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(8863,1),(8893,1),(15583,1)] [] [3,5,5,5,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n52 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3150231015573860747693,18889465931478580854784,9450693046721582243079,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(8893,1)] [15583] [3,5,5,3,3,5,0,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n51 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n53 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(4447,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,50406129356537070114023,302231454903657293676544,151218388069611210342069,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(4447,1),(8863,1),(15583,1)] [] [3,5,3,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n54 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1575292626364214409647,9444732965739290427392,4725877879092643228941,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(4447,1),(8863,1)] [8893,15583] [3,5,0,3,3,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n52 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n53 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n55 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3150384283749234526823,18889465931478580854784,9451152851247703580469,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(8893,1),(15583,1)] [] [3,5,3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n56 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,98455826617844908847,590295810358705651712,295367479853534726541,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8893,1)] [15583] [3,5,3,3,0,3,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n55 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n57 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1575369269069250639917,9444732965739290427392,4726107807207751919751,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(4447,1),(15583,1)] [] [3,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n58 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,49233448888963939013,295147905179352825856,147700346666891817039,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(4447,1)] [8191,8221,8863,8893,15583] [0,3,0,3,0,3,29,3,3,0,0,3,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n42 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8221 1 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n50 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n54 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n56 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n57 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n59 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6605932954394812921602191729,39614081257132168796771975168,19817798863184438764806575187,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(16381,1),(17791,1)] [] [7,7,181,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n60 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51611752046589792372699941,309485009821345068724781056,154835256139769377118099823,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(16381,1)] [17791] [3,7,181,5,5,41,3,5,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n59 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n61 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8191,1),(8221,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3303168111192717944010961019,19807040628566084398385987584,9909504333578153832032883057,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8191,1),(8221,1),(8863,1),(15583,1),(17791,1)] [] [7,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n62 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(8191,1),(8221,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25807451377426102760807351,154742504910672534362390528,77422354132278308282422053,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(8191,1),(8221,1),(8863,1),(15583,1)] [16381,17791] [3,5,41,0,5,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n60 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n61 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n63 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,206448652299959821139720681,1237940039285380274899124224,619345956899879463419162043,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(16381,1),(17791,1)] [] [7,181,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n64 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1612970753172638701501949,9671406556917033397649408,4838912259517916104505847,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(16381,1)] [17791] [3,5,41,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n63 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n65 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8191,1),(8221,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,103230627616688291005155491,618970019642690137449562112,309691882850064873015466473,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8191,1),(8221,1),(8863,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n66 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8221,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,806534609562119748733439,4835703278458516698824704,2419603828686359246200317,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8221,1),(8863,1)] [15583,16381,17791] [3,5,41,0,3,5,0,17,3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n62 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n64 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n65 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n67 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,206458696645307816685524891,1237940039285380274899124224,619376089935923450056574673,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1),(16381,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n68 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1613049229031408381726039,9671406556917033397649408,4839147687094225145178117,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1),(16381,1)] [17791] [3,41,5,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n67 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n69 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8191,1),(8221,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,103235650095947520082481801,618970019642690137449562112,309706950287842560247445403,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8191,1),(8221,1),(15583,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
