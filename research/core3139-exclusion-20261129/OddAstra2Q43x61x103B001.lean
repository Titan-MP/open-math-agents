import OddAstra2Q43x61x103B000
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n70 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(8221,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,806573849886836338118429,4835703278458516698824704,2419721549660509014355287,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(8221,1),(15583,1)] [16381,17791] [3,41,0,3,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n68 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n69 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n71 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6452248300472624444962499,38685626227668133590597632,19356744901417873334887497,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(16381,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n72 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,50411023200814726426271,302231454903657293676544,151233069602444179278813,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(16381,1)] [17791] [3,41,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n71 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n73 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8221,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3226321093289253820199489,19342813113834066795298816,9678963279867761460598467,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8221,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n74 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8221,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8221,25207050304491387836981,151115727451828646838272,75621150913474163510943,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8221,1)] [8863,15583,16381,17791] [3,41,0,3,0,0,3,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n66 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n70 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n72 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n73 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n75 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3303368249059369410133391339,19807040628566084398385987584,9910104747178108230400174017,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1),(16381,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n76 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25809015042395163172870631,154742504910672534362390528,77427045127185489518611893,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1),(16381,1)] [17791] [3,5,3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n75 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n77 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(8191,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1651784953790690118942836729,9903520314283042199192993792,4955354861372070356828510187,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(8191,1),(8863,1),(15583,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n78 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(4111,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,12905295294075989350404941,77371252455336267181195264,38715885882227968051214823,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(4111,1),(8191,1),(8863,1),(15583,1)] [16381,17791] [3,5,0,3,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n76 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n77 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n79 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,103236882326375723720397971,618970019642690137449562112,309710646979127171161193913,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(16381,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n80 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,806583477228161744541359,4835703278458516698824704,2419750431684485233624077,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(16381,1)] [17791] [3,5,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n79 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n81 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(8191,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,51621592279796322141125681,309485009821345068724781056,154864776839388966423377043,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(8191,1),(8863,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n82 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(4111,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,403316358096323353246949,2417851639229258349412352,1209949074288970059740847,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(4111,1),(8191,1),(8863,1)] [15583,16381,17791] [3,5,0,3,3,0,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n78 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n80 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n81 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n83 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,103241905109945314973141081,618970019642690137449562112,309725715329835944919423243,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(15583,1),(16381,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n84 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,806622719930436669173549,4835703278458516698824704,2419868159791310007520647,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(15583,1),(16381,1)] [17791] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n83 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n85 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4111,1),(8191,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,51624103824892379887979891,309485009821345068724781056,154872311474677139663939673,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4111,1),(8191,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n86 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,403335980645272373921039,2417851639229258349412352,1210007941935817121763117,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(8191,1),(15583,1)] [16381,17791] [3,0,3,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n84 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n85 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n87 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3226516575020430494251409,19342813113834066795298816,9679549725061291482754227,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n88 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25208577591357418846661,151115727451828646838272,75625732774072256539983,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(16381,1)] [17791] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n87 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n89 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1613356771014733299457499,9671406556917033397649408,4840070313044199898372497,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8191,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n90 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,12605058241304475781271,75557863725914323419136,37815174723913427343813,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1),(8191,1)] [8221,8863,15583,16381,17791] [3,0,0,3,3,0,0,3,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8221 1 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n74 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n82 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n86 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n88 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n89 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n91 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,403267990622966419730309,2417851639229258349412352,1209803971868899259190927,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n92 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3150708262413148914761,18889465931478580854784,9452124787239446744283,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(8221,1),(8863,1),(15583,1)] [17791] [3,5,41,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n91 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n93 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12602933416760870590301,75557863725914323419136,37808800250282611770903,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n94 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,98465951600795964929,590295810358705651712,295397854802387894787,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(8221,1),(8863,1)] [15583,17791] [3,5,41,3,0,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n92 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n93 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n95 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12603546587223479438711,75557863725914323419136,37810639761670438316133,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n96 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,98470742264294510819,590295810358705651712,295412226792883532457,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(8221,1),(15583,1)] [17791] [3,41,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n95 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n97 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,393886105883195436479,2361183241434822606848,1181658317649586309437,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n98 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8221,3077408168049247691,18446744073709551616,9232224504147743073,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8221,1)] [8863,15583,17791] [3,41,3,0,0,3,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n94 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n96 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n97 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n99 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201658522010827752282119,1208925819614629174706176,604975566032483256846357,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n100 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1575545756815527939251,9444732965739290427392,4726637270446583817753,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(4111,1),(8863,1),(15583,1)] [17791] [3,5,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n99 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n101 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6302233216920561853391,37778931862957161709568,18906699650761685560173,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n102 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,49238964484961952539,295147905179352825856,147716893454885857617,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(4111,1),(8863,1)] [15583,17791] [3,5,3,3,0,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n100 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n101 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n103 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,49241360108078668529,295147905179352825856,147724080324236005587,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(4111,1),(15583,1)] [] [3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n104 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,1538891251532715881,9223372036854775808,4616673754598147643,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4111,1)] [4447,8191,8221,8863,15583] [0,3,0,3,29,3,3,0,3,0,3,17,3,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n58 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n90 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8221 1 4111 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n98 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n102 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n103 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n105 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,6606084711289444534187938769,39614081257132168796771975168,19818254133868333602563816307,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1),(16447,1)] [] [7,7,181,5,5,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n106 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103226349534953927481382639,618970019642690137449562112,309679048604861782444147917,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1)] [16447] [3,5,5,5,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n105 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n107 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,3303243994272134801265698459,19807040628566084398385987584,9909731982816404403797095377,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1),(16447,1)] [] [5,5,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n108 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,51616325562591271595141029,309485009821345068724781056,154848976687773814785423087,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381,16447] [3,5,5,0,5,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n106 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n107 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n109 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,206453395007248892263975241,1237940039285380274899124224,619360185021746676791925723,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1),(16447,1)] [] [5,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n110 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3226030432106947486583671,19342813113834066795298816,9678091296320842459751013,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1)] [16447] [3,5,5,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n109 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n111 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,103232999115095273581235651,618970019642690137449562112,309698997345285820743706953,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(16447,1)] [] [5,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n112 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1613113684719370420768381,9671406556917033397649408,4839341054158111262305143,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1)] [15583,16381,16447] [3,5,5,0,3,5,0,0,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n108 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n110 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n111 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n113 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,3303413776127758893909115451,19807040628566084398385987584,9910241328383276681727346353,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1),(16447,1)] [] [5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n114 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51618978565381773924402181,309485009821345068724781056,154856935696145321773206543,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1)] [16447] [3,5,3,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n113 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n115 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,1651807718714515176119257961,9903520314283042199192993792,4955423156143545528357773883,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1),(16447,1)] [] [5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n116 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25811064857398334058651991,154742504910672534362390528,77433194572195002175955973,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1)] [16381,16447] [3,5,0,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n114 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n115 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n117 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,103238305138562445057674339,618970019642690137449562112,309714915415687335173023017,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1),(16447,1)] [] [5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n118 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1613196596376880183609309,9671406556917033397649408,4839589789130640550827927,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1)] [16447] [3,5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n117 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n119 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,51622303729318416913949729,309485009821345068724781056,154866911187955250741849187,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1),(16447,1)] [] [5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n120 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,806647538057690347594399,4835703278458516698824704,2419942614173071042783197,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1)] [8893,15583,16381,16447] [3,5,0,0,3,3,0,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n112 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n116 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n118 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n119 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n121 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,206463439583343804126149051,1237940039285380274899124224,619390318750031412378447153,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1),(16447,1)] [] [5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n122 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3226187388150991527963781,19342813113834066795298816,9678562164452974583891343,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1)] [16447] [3,5,5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n121 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n123 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,103238021709735003943427561,618970019642690137449562112,309714065129205011830282683,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1),(16447,1)] [] [5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n124 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1613192167532187998629591,9671406556917033397649408,4839576502596563995888773,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1)] [16381,16447] [3,5,0,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n122 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n123 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n125 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,6452396526797691882784739,38685626227668133590597632,19357189580393075648354217,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16381,1),(16447,1)] [] [5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n126 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,100824825645224467311709,604462909807314587353088,302474476935673401935127,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8893,1),(16381,1)] [16447] [3,5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n125 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n127 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8893,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,3226395210976124425364129,19342813113834066795298816,9679185632928373276092387,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8893,1),(16447,1)] [] [5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n128 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,50415490315611599520799,302231454903657293676544,151246470946834798562397,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(8191,1),(8893,1)] [15583,16381,16447] [3,5,0,3,0,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n124 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n126 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n127 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n129 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(15583,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,103243327991356111205328329,618970019642690137449562112,309729983974068333615984987,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(15583,1),(16381,1),(16447,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n130 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1613275083223598259850999,9671406556917033397649408,4839825249670794779552997,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1),(15583,1),(16381,1)] [16447] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n129 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n131 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(8191,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,51624815309028625046263619,309485009821345068724781056,154874445927085875138790857,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(8191,1),(15583,1),(16447,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n132 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,806686783876716521972989,4835703278458516698824704,2420060351630149565918967,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(823,1),(4447,1),(8191,1),(15583,1)] [16381,16447] [3,0,3,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n130 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n131 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n133 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(16381,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,3226561042917950725598081,19342813113834066795298816,9679683128753852176794243,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(16381,1),(16447,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n134 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,50418081597246509179711,302231454903657293676544,151254244791739527539133,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(4447,1),(16381,1)] [16447] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n133 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n135 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8191,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,1613379006320794481006891,9671406556917033397649408,4840137018962383443020673,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8191,1),(16447,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n136 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,25210579718151892844821,151115727451828646838272,75631739154455678534463,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(277,1),(487,1),(823,1),(4447,1),(8191,1)] [8863,8893,15583,16381,16447] [3,0,0,3,3,0,0,3,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n120 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n128 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n132 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n134 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n135 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n137 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,403277254825068343458149,2417851639229258349412352,1209831764475205030374447,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16447,1)] [] [5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n138 (hp : ∀ e ∈ ([(127,1),(191,1),(257,1),(823,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6301590228615708899419,37778931862957161709568,18904770685847126698257,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(257,1),(823,1),(8863,1),(8893,1),(15583,1)] [16447] [3,5,5,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16447 6 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n137 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n139 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16447,12603222941654898496061,75557863725914323419136,37809668824964695488183,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16447,1)] [] [5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
