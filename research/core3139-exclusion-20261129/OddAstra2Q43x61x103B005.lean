import OddAstra2Q43x61x103B004
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n350 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(8863,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,12906318822976071530836121,77371252455336267181195264,38718956468928214592508363,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(8863,1),(8893,1),(12241,1),(15583,1)] [] [3,5,5,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n351 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,403348345427026043477969,2417851639229258349412352,1210045036281078130433907,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(8893,1),(12241,1)] [15583] [3,5,5,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n350 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n352 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6453686587324281826668401,38685626227668133590597632,19361059761972845480005203,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(8893,1),(15583,1)] [] [3,5,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n353 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,201690648015589119526889,1208925819614629174706176,605071944046767358580667,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(8893,1)] [12241,15583] [3,5,5,0,3,0,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n351 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n352 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n354 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6453885056311097503387859,38685626227668133590597632,19361655168933292510163577,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(8863,1),(12241,1),(15583,1)] [] [3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n355 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,201696850569434928072251,1208925819614629174706176,605090551708304784216753,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(8863,1),(12241,1)] [15583] [3,5,3,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n354 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n356 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(4447,1),(6121,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3227206145713604102461979,19342813113834066795298816,9681618437140812307385937,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(4447,1),(6121,1),(8863,1),(15583,1)] [] [3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n357 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(6121,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,100856663862062837572931,604462909807314587353088,302569991586188512718793,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(4447,1),(6121,1),(8863,1)] [8893,12241,15583] [3,5,0,0,3,3,0,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n353 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n355 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n356 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n358 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,403367969532254520370259,2417851639229258349412352,1210103908596763561110777,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(8893,1),(12241,1),(15583,1)] [] [3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n359 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,12606057958172877585851,75557863725914323419136,37818173874518632757553,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(8893,1),(12241,1)] [15583] [3,5,3,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n358 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n360 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,201700460869776155476379,1208925819614629174706176,605101382609328466429137,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(6121,1),(8893,1),(15583,1)] [] [3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n361 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6303543890366488334531,37778931862957161709568,18910631671099465003593,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8893,1)] [12241,15583] [3,5,0,3,0,3,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n359 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n360 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n362 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,201706663725394788270161,1208925819614629174706176,605119991176184364810483,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(12241,1),(15583,1)] [] [3,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n363 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,6303737742043718275529,37778931862957161709568,18911213226131154826587,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(12241,1)] [15583] [3,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n362 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n364 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(6121,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,100861570840874234049641,604462909807314587353088,302584712522622702148923,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(4447,1),(6121,1),(15583,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n365 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,3152126355612253865249,18889465931478580854784,9456379066836761595747,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(6121,1)] [8191,8863,8893,12241,15583] [0,0,0,29,3,3,0,0,17,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n349 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n357 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n361 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n363 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n364 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n366 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(3061,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,52867555660853077030669366121,316912650057057350374175801344,158602666982559231092008098363,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(3061,1),(8863,1),(8893,1),(15583,1),(16381,1)] [] [3,5,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n367 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(3061,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,26435391515661287708821975331,158456325028528675187087900672,79306174546983863126465925993,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(3061,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381] [3,5,5,0,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n366 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n368 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1652217134494991241348647969,9903520314283042199192993792,4956651403484973724045943907,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n369 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,826158998147150556003099659,4951760157141521099596496896,2478476994441451668009298977,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8191,1),(8863,1),(8893,1)] [15583,16381] [3,5,5,0,3,3,0,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n367 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n368 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n370 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(3061,1),(4447,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,26436750255685779102146257859,158456325028528675187087900672,79310250767057337306438773577,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(3061,1),(4447,1),(8863,1),(15583,1),(16381,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n371 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(3061,1),(4447,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,13219182061188096979774128449,79228162514264337593543950336,39657546183564290939322385347,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(3061,1),(4447,1),(8191,1),(8863,1),(15583,1)] [16381] [3,5,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n370 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n372 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,826201461497720235047502251,4951760157141521099596496896,2478604384493160705142506753,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(8863,1),(16381,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n373 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,413125949034114305919912761,2475880078570760549798248448,1239377847102342917759738283,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(8191,1),(8863,1)] [8893,15583,16381] [3,5,0,0,3,3,3,0,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n369 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n371 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n372 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n374 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1652297519807774155195240259,9903520314283042199192993792,4956892559423322465585720777,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(8893,1),(15583,1),(16381,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n375 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(8191,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,826199193257156346084134849,4951760157141521099596496896,2478597579771469038252404547,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(8191,1),(8893,1),(15583,1)] [16381] [3,5,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n374 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n376 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51637610995725214245015851,309485009821345068724781056,154912832987175642735047553,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8893,1),(16381,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n377 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,25820381641290838769362361,154742504910672534362390528,77461144923872516308087083,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8191,1),(8893,1)] [15583,16381] [3,5,0,3,3,0,3,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n375 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n376 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n378 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,826241658673695228624000161,4951760157141521099596496896,2478724976021085685872000483,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(15583,1),(16381,1)] [] [3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n379 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,413146048849046921290469771,2475880078570760549798248448,1239438146547140763871409313,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(4447,1),(8191,1),(15583,1)] [16381] [3,0,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n378 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n380 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25821708770717421314245529,154742504910672534362390528,77465126312152263942736587,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(16381,1)] [] [3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n381 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,12911642545689908917952819,77371252455336267181195264,38734927637069726753858457,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1),(8191,1)] [8863,8893,15583,16381] [3,0,0,3,3,0,0,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n373 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n377 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n379 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n380 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n382 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(3061,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3227370469498386974584541,19342813113834066795298816,9682111408495160923753623,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(3061,1),(8863,1),(8893,1),(15583,1)] [] [3,5,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n383 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,100861799309870657551349,604462909807314587353088,302585397929611972654047,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(8863,1),(8893,1)] [15583] [3,3,3,0,17,5,3,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n382 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n384 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(3061,1),(4447,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1613866690414857401999039,9671406556917033397649408,4841600071244572205997117,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(3061,1),(4447,1),(8863,1),(15583,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n385 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,50436570508376792323271,302231454903657293676544,151309711525130376969813,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(4447,1),(8863,1)] [8893,15583] [0,3,3,0,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n383 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n384 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n386 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,100866706538536973029439,604462909807314587353088,302600119615610919088317,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(8893,1),(15583,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n387 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3152286856463293708871,18889465931478580854784,9456860569389881126613,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(8893,1)] [15583] [3,3,0,17,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n386 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n388 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,1576320662396521660109,9444732965739290427392,4728961987189564980327,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(4447,1)] [5503,6121,8191,8863,8893] [0,0,0,3,29,3,3,0,3,17,3,0,3,67] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 5503 7 43 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n307 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n365 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n381 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n385 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n387 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n389 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8863,1),(15583,1),(16381,1),(17791,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,108252561141580878418804176646907,649037107316853453566312041152512,324757683424742635256412529940721,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8863,1),(15583,1),(16381,1),(17791,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n390 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,54128491521346821319577710319627,324518553658426726783156020576256,162385474564040463958733130958881,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1),(16381,1),(17791,1)] [24481] [0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n389 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n391 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(8863,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,845770670489558883717260443703,5070602400912917605986812821504,2537312011468676651151781331109,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(8863,1),(15583,1),(16381,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n392 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,422902609266888211085453416583,2535301200456458802993406410752,1268707827800664633256360249749,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1),(16381,1)] [17791,24481] [3,0,5,3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n390 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n391 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n393 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(15583,1),(17791,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,54129584781801414756634211031977,324518553658426726783156020576256,162388754345404244269902633095931,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(15583,1),(17791,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n394 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,27065897933664111679913376791897,162259276829213363391578010288128,81197693800992335039740130375691,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1),(15583,1),(17791,1)] [24481] [0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n393 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n395 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,422911150844269386272393644733,2535301200456458802993406410752,1268733452532808158817180934199,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(15583,1),(24481,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n396 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,211464212960446940785113786413,1267650600228229401496703205376,634392638881340822355341359239,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1),(15583,1)] [16381,17791,24481] [3,0,5,0,3,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n392 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n394 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n395 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n397 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(16381,1),(17791,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,3383109624330994531858925369123,20282409603651670423947251286016,10149328872992983595576776107369,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(16381,1),(17791,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n398 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1691623908804203425696871265203,10141204801825835211973625643008,5074871726412610277090613795609,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1),(16381,1),(17791,1)] [24481] [0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n397 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n399 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,26432029553257728060726807167,158456325028528675187087900672,79296088659773184182180421501,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(16381,1),(24481,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n400 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,13216554624460922723391889487,79228162514264337593543950336,39649663873382768170175668461,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1),(16381,1)] [17791,24481] [3,0,5,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n398 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n399 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n401 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,845863588121313122512854681233,5070602400912917605986812821504,2537590764363939367538564043699,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n402 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,6608680723335536171619740357,39614081257132168796771975168,19826042170006608514859221071,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(12241,1)] [15583,16381,17791] [3,5,0,3,3,0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n396 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n400 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n401 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n403 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,27066456711229792769964477155987,162259276829213363391578010288128,81199370133689378309893431467961,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1),(16381,1),(17791,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n404 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,211468578655552874769549903023,1267650600228229401496703205376,634405735966658624308649709069,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n403 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n405 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,13534054509595460141552959671857,81129638414606681695789005144064,40602163528786380424658879015571,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(15583,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n406 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,105740744018535718041473857253,633825300114114700748351602688,317222232055607154124421571759,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(15583,1)] [16381,17791] [3,5,0,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n404 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n405 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n407 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,845881051040807872615844213243,5070602400912917605986812821504,2537643153122423617847532639729,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(16381,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n408 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6608817160062520054724430647,39614081257132168796771975168,19826451480187560164173291941,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n407 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n409 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,422966344489057889298356629673,2535301200456458802993406410752,1268899033467173667895069889019,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n410 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,3304610302061663010087773117,19807040628566084398385987584,9913830906184989030263319351,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1)] [12241,15583,16381,17791] [3,5,0,0,5,3,0,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n402 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n406 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n408 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n409 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n411 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(15583,1),(16381,1),(17791,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,3383274222748268455602928684553,20282409603651670423947251286016,10149822668244805366808786053659,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(15583,1),(16381,1),(17791,1),(24481,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n412 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(12241,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1691706211374598838488437973433,10141204801825835211973625643008,5075118634123796515465313920299,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(12241,1),(15583,1),(16381,1),(17791,1)] [24481] [0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n411 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n413 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,13217197649433378593102854157,79228162514264337593543950336,39651592948300135779308562471,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(12241,1),(15583,1),(16381,1)] [17791] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n412 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n414 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(12241,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,845904741918645936515401711763,5070602400912917605986812821504,2537714225755937809546205135289,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(12241,1),(15583,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n415 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6609002255448922779812311727,39614081257132168796771975168,19827006766346768339436935181,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(12241,1),(15583,1)] [16381,17791] [3,0,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n413 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n414 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n416 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(12241,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,52869211637003762712177969137,316912650057057350374175801344,158607634911011288136533907411,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(12241,1),(16381,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n417 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,413063932187258895902014373,2475880078570760549798248448,1239191796561776687706043119,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(12241,1),(16381,1)] [17791] [3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n416 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n418 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(12241,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,26436219554282267283770816507,158456325028528675187087900672,79308658662846801851312449521,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(12241,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n419 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,206544574113047897950882103,1237940039285380274899124224,619633722339143693852646309,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(12241,1)] [15583,16381,17791] [3,0,3,0,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n415 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n417 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n418 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
