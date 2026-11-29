import OddAstra2Q43x61x103B003
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n280 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25813762104205756275597581,154742504910672534362390528,77441286312617268826792743,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(12241,1),(15583,1)] [] [3,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n281 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,806731832429455387679909,4835703278458516698824704,2420195497288366163039727,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(12241,1)] [15583] [3,3,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n280 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n282 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,12907935449705369999422661,77371252455336267181195264,38723806349116109998267983,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1),(15583,1)] [] [3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n283 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,403398868254284488848029,2417851639229258349412352,1210196604762853466544087,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1)] [8191,8863,8893,12241,15583] [0,3,0,5,0,3,29,3,3,0,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n263 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n274 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n279 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n281 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n282 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n284 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6765817646550569369762174924741,40564819207303340847894502572032,20297452939651708109286524774223,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1),(15583,1),(16381,1)] [] [3,5,5,3,47,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n285 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3383115337457768982829007680151,20282409603651670423947251286016,10149346012373306948487023040453,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381] [3,5,5,0,3,47,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n284 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n286 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,211445369561068297700967669149,1267650600228229401496703205376,634336108683204893102903007447,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5,3,47,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n287 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,105729138762878360690350172639,633825300114114700748351602688,317187416288635082071050517917,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(8893,1)] [15583,16381] [3,5,5,0,5,3,3,47,3,0,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n285 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n286 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n288 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3383289224582298660444438534839,20282409603651670423947251286016,10149867673746895981333315604517,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1),(15583,1),(16381,1)] [] [3,5,3,3,47,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n289 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1691747880993444132085977415229,10141204801825835211973625643008,5075243642980332396257932245687,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1),(8863,1),(15583,1)] [16381] [3,5,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n288 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n290 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,105734573084231498917823369471,633825300114114700748351602688,317203719252694496753470108413,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1),(16381,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n291 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,52870513896156535476215812181,316912650057057350374175801344,158611541688469606428647436543,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1),(8863,1)] [8893,15583,16381] [3,5,0,5,3,0,3,3,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n287 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n289 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n290 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n292 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,211455657011678632000916445239,1267650600228229401496703205376,634366971035035896002749335717,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8893,1),(15583,1),(16381,1)] [] [3,5,3,47,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n293 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8191,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,105734282802189101686069629629,633825300114114700748351602688,317202848406567305058208888887,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8191,1),(8893,1),(15583,1)] [16381] [3,5,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n292 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n294 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6608413332778508232333075071,39614081257132168796771975168,19825239998335524696999225213,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8893,1),(16381,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n295 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3304408376093569435995373781,19807040628566084398385987584,9913225128280708307986121343,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8893,1)] [15583,16381] [3,5,0,5,3,3,3,0,3,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n293 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n294 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n296 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,105739717387938252165531927581,633825300114114700748351602688,317219152163814756496595782743,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1),(15583,1),(16381,1)] [] [3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n297 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,52873086205030353671196631391,316912650057057350374175801344,158619258615091061013589894173,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1),(15583,1)] [16381] [3,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n296 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n298 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3304578217796696964937049909,19807040628566084398385987584,9913734653390090894811149727,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(16381,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n299 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,1652389975091431831988240999,9903520314283042199192993792,4957169925274295495964722997,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8191,1)] [8863,8893,15583,16381] [3,0,5,0,3,3,3,0,0,3,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n291 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n295 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n297 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n298 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n300 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,413028364968595895840435561,2475880078570760549798248448,1239085094905787687521306683,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1),(15583,1)] [] [3,5,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n301 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12907964688423679732676129,77371252455336267181195264,38723894065271039198028387,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(8893,1)] [15583] [3,5,5,5,3,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n300 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n302 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,206537404589603727516295619,1237940039285380274899124224,619612213768811182548886857,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1),(15583,1)] [] [3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n303 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,6454708081572034608254891,38685626227668133590597632,19364124244716103824764673,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1),(8863,1)] [8893,15583] [3,5,5,0,3,3,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n301 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n302 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n304 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,12908592699571371222814019,77371252455336267181195264,38725778098714113668442057,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8893,1),(15583,1)] [] [3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n305 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,403419408630639657672491,2417851639229258349412352,1210258225891918973017473,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8893,1)] [15583] [3,5,5,3,3,0,3,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n304 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n306 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6455022122455176861335201,38685626227668133590597632,19365066367365530584005603,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(5503,1),(15583,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n307 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,201732386166699039432089,1208925819614629174706176,605197158500097118296267,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(5503,1)] [6121,8191,8863,8893,15583] [0,3,5,0,0,3,29,3,3,0,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n283 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n299 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n303 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n305 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n306 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n308 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,422819545943594962034569340741,2535301200456458802993406410752,1268458637830784886103708022223,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(8863,1),(8893,1),(15583,1),(16381,1),(24481,1)] [] [7,181,5,5,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n309 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(8863,1),(8893,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,211418408639171027746626498101,1267650600228229401496703205376,634255225917513083239879494303,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(8863,1),(8893,1),(12241,1),(15583,1),(16381,1)] [24481] [3,5,0,5,5,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n308 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n310 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,211422678763444620842754256151,1267650600228229401496703205376,634268036290333862528262768453,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(15583,1),(24481,1)] [] [5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n311 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,105715657478997001909078667111,633825300114114700748351602688,317146972436991005727236001333,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(8893,1),(12241,1),(15583,1)] [16381,24481] [3,0,5,5,0,5,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n309 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n310 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n312 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,13213958729033610120697893149,79228162514264337593543950336,39641876187100830362093679447,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(16381,1),(24481,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n313 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6607249246440113618212610189,39614081257132168796771975168,19821747739320340854637830567,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(12241,1),(16381,1)] [24481] [3,0,5,5,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n312 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n314 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,6607382696386930010294636639,39614081257132168796771975168,19822148089160790030883909917,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n315 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,3303826297392770322128044079,19807040628566084398385987584,9911478892178310966384132237,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(8893,1),(12241,1)] [15583,16381,24481] [3,0,5,5,0,3,5,0,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n311 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n313 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n314 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n316 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,105717839986959060602655076781,633825300114114700748351602688,317153519960877181807965230343,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(8893,1),(15583,1),(16381,1)] [] [3,5,5,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n317 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,52862146836773192442240872591,316912650057057350374175801344,158586440510319577326722617773,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381] [3,5,5,0,3,5,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n316 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n318 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3303894505143365366969968709,19807040628566084398385987584,9911683515430096100909906127,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n319 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1652048097895690478044747799,9903520314283042199192993792,4956144293687071434134243397,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1),(8893,1)] [12241,15583,16381] [3,5,5,0,0,3,3,0,17,3,5,3,5,3,67,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n315 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n317 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n318 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n320 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,211433545576427167004130198839,1267650600228229401496703205376,634300636729281501012390596517,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(8863,1),(15583,1),(16381,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n321 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(8863,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,105721091107432088202996518279,633825300114114700748351602688,317163273322296264608989554837,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(8863,1),(12241,1),(15583,1),(16381,1)] [24481] [3,0,5,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n320 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n322 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,105723226409652336544217719229,633825300114114700748351602688,317169679228957009632653157687,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(15583,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n323 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,52863772496244199650249953069,316912650057057350374175801344,158591317488732598950749859207,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(8191,1),(8863,1),(12241,1),(15583,1)] [16381,24481] [3,0,5,0,3,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n321 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n322 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n324 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,6607722306084837985690265471,39614081257132168796771975168,19823166918254513957070796413,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(16381,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n325 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3303996109177913556751543631,19807040628566084398385987584,9911988327533740670254630893,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(12241,1),(16381,1)] [24481] [3,0,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n324 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n326 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,1652098903014241495839807941,9903520314283042199192993792,4956296709042724487519423823,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8191,1),(8863,1),(12241,1)] [15583,16381] [3,5,0,3,3,0,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n323 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n325 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n327 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(6121,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,52864863872934548802429677999,316912650057057350374175801344,158594591618803646407289033997,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(6121,1),(8863,1),(15583,1),(16381,1)] [] [3,5,3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n328 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(6121,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,26434045539540131203266069989,158456325028528675187087900672,79302136618620393609798209967,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(6121,1),(8191,1),(8863,1),(15583,1)] [16381] [3,5,0,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n327 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n329 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(6121,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1652133010724451342282182711,9903520314283042199192993792,4956399032173354026846548133,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(6121,1),(8863,1),(16381,1)] [] [3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n330 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(6121,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,826116933694156702559877821,4951760157141521099596496896,2478350801082470107679633463,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(6121,1),(8191,1),(8863,1)] [8893,12241,15583,16381] [3,5,0,0,0,3,3,0,17,5,3,5,3,67,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n319 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n326 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n328 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n329 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n331 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,13214601627707977488838509239,79228162514264337593543950336,39643804883123932466515527717,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(8893,1),(15583,1),(16381,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n332 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(8893,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6607570708907861298185212679,39614081257132168796771975168,19822712126723583894555638037,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(8893,1),(12241,1),(15583,1),(16381,1)] [24481] [3,0,5,5,3,3,5,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n331 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n333 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,6607704165347417350044333629,39614081257132168796771975168,19823112496042252050133000887,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(15583,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n334 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3303987038438696776352791469,19807040628566084398385987584,9911961115316090329058374407,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(8893,1),(12241,1),(15583,1)] [16381,24481] [3,0,5,0,3,3,5,5,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n332 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n333 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n335 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,412982801302302832385571071,2475880078570760549798248448,1238948403906908497156713213,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(16381,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n336 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,206499835412829907733825231,1237940039285380274899124224,619499506238489723201475693,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(12241,1),(16381,1)] [24481] [3,0,5,3,3,5,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n335 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n337 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,103256220735394040305705541,618970019642690137449562112,309768662206182120917116623,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(8893,1),(12241,1)] [15583,16381] [3,5,0,3,0,3,5,5,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n334 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n336 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n338 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3304055249507803202858564399,19807040628566084398385987584,9912165748523409608575693197,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8893,1),(15583,1),(16381,1)] [] [3,5,3,3,3,5,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n339 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8191,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1652128474984336489507020389,9903520314283042199192993792,4956385424953009468521061167,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8191,1),(8893,1),(15583,1)] [16381] [3,5,0,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n338 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n340 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103258352468093445407952311,618970019642690137449562112,309775057404280336223856933,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8893,1),(16381,1)] [] [3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n341 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,51632328005991905948143421,309485009821345068724781056,154896984017975717844430263,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8191,1),(8893,1)] [12241,15583,16381] [3,5,0,0,3,0,3,17,5,3,5,3,67,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n337 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n339 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n340 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n342 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3304156858485692026653507341,19807040628566084398385987584,9912470575457076079960522023,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(12241,1),(15583,1),(16381,1)] [] [3,3,3,5,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n343 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(8191,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1652179282574708710720888751,9903520314283042199192993792,4956537847724126132162666253,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(8191,1),(12241,1),(15583,1)] [16381] [3,0,3,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n342 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n344 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103261527952418149071440549,618970019642690137449562112,309784583857254447214321647,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(12241,1),(16381,1)] [] [3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n345 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8191,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,51633915845080096394858039,309485009821345068724781056,154901747535240289184574117,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(8191,1),(12241,1)] [15583,16381] [3,0,3,3,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n343 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n344 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n346 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(6121,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1652213391944360827967169221,9903520314283042199192993792,4956640175833082483901507663,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(6121,1),(15583,1),(16381,1)] [] [3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n347 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(6121,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,826157126757600851100609431,4951760157141521099596496896,2478471380272802553301828293,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(6121,1),(8191,1),(15583,1)] [16381] [3,0,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n346 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n348 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(6121,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51634981831284330566643869,309485009821345068724781056,154904945493852991699931607,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(6121,1),(16381,1)] [] [3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n349 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(6121,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,25819066978819971410254559,154742504910672534362390528,77457200936459914230763677,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(6121,1),(8191,1)] [8863,8893,12241,15583,16381] [3,0,0,0,3,3,0,0,3,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n330 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n341 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n345 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n347 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n348 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
