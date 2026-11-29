import OddAstra2Q43x61x103B008
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n630 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(3323,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3323,193098758583125347,1152921504606846976,579296275749376041,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(3323,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n631 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,48289217087745159,288230376151711744,144867651263235477,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(127,1),(191,1),(277,1),(487,1),(823,1)] [1031,1523,1667,2063,3323] [3,23,5,3,7,3,3,5,3,5,5,3,5,3,11,3,5,37,23,11,0,5,29,0,11,0,0,7,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n626 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n627 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n628 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n629 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3323 2 831 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n630 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n632 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,48301042981330561,288230376151711744,144903128943991683,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1031,1)] [] [23,3,3,3,5,3,5,3,3,5,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n633 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(191,1),(277,1),(487,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,24158083687608217,144115188075855872,72474251062824651,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(191,1),(277,1),(487,1),(1523,1)] [] [23,3,3,5,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n634 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,24159453083510149,144115188075855872,72478359250530447,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(191,1),(277,1),(487,1),(1667,1)] [] [23,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n635 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,96648934694941753,576460752303423488,289946804084825259,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(487,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n636 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,6043486464201399,36028797018963968,18130459392604197,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(487,1)] [617,761,823,1031,1523,1667,2063] [7,3,23,7,3,7,3,5,7,3,5,3,5,3,0,3,3,5,3,3,11,3,13,5,37,23,11,5,29,0,0,11,0,5,7,5,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n622 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n625 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n631 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n632 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n633 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n634 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n635 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n637 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(1951,1),(2467,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2467,193297631228229401,1152921504606846976,579892893684688203,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(1951,1),(2467,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n638 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(617,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,48343996136123851,288230376151711744,145031988408371553,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(617,1),(1951,1)] [2467] [23,0,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2467 2 617 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n637 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n639 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(2467,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2467,6043647106572011,36028797018963968,18130941319716033,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(2467,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n640 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,1511524225680961,9007199254740992,4534572677042883,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(617,1)] [1951,2467] [3,23,3,0,3,5,7,3,5,3,3,0,3,5,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n638 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2467 2 617 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n639 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n641 (hp : ∀ e ∈ ([(139,1),(43,1),(191,1),(277,1),(761,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,386400921553909267,2305843009213693952,1159202764661727801,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(191,1),(277,1),(761,1),(823,1),(1951,1)] [] [23,3,17,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n642 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(191,1),(277,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,12081217947098137,72057594037927936,36243653841294411,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(191,1),(277,1),(761,1),(823,1)] [1951] [3,23,5,3,3,5,3,3,0,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n641 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n643 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(191,1),(277,1),(761,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,48358803062032387,288230376151711744,145076409186097161,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(191,1),(277,1),(761,1),(1951,1)] [] [23,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n644 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(191,1),(277,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,1511987179284457,9007199254740992,4535961537853371,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(191,1),(277,1),(761,1)] [823,1951] [3,23,3,3,5,7,3,0,3,3,0,5,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n642 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n643 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n645 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(1031,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,1546135056856162873,9223372036854775808,4638405170568488619,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(1031,1),(1951,1)] [] [23,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n646 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,48341485632099403,288230376151711744,145024456896298209,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1031,1)] [1951] [23,3,5,3,5,3,3,0,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n645 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n647 (hp : ∀ e ∈ ([(139,1),(43,1),(191,1),(277,1),(823,1),(1523,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,773309597275432081,4611686018427387904,2319928791826296243,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(191,1),(277,1),(823,1),(1523,1),(1951,1)] [] [23,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n648 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(191,1),(277,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,24178311344849491,144115188075855872,72534934034548473,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(191,1),(277,1),(823,1),(1523,1)] [1951] [23,5,5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n647 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n649 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(1667,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,773353432167600157,4611686018427387904,2320060296502800471,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(1667,1),(1951,1)] [] [23,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n650 (hp : ∀ e ∈ ([(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,24179681887351927,144115188075855872,72539045662055781,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(127,1),(191,1),(277,1),(823,1),(1667,1)] [1951] [23,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n649 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n651 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,3093769759742254129,18446744073709551616,9281309279226762387,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(1951,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n652 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,193454337860761407,1152921504606846976,580363013582284221,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(1951,1)] [2063] [23,5,3,3,3,29,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n651 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n653 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(191,1),(277,1),(823,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,96729859223104819,576460752303423488,290189577669314457,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(191,1),(277,1),(823,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n654 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,6048546698875677,36028797018963968,18145640096627031,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(127,1),(191,1),(277,1),(823,1)] [1031,1523,1667,1951,2063] [3,23,5,3,5,3,5,3,3,0,5,3,11,3,5,11,5,29,0,7,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n646 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n648 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n650 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n652 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n653 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n655 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(1031,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,193501714284550153,1152921504606846976,580505142853650459,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(1031,1),(1951,1)] [] [23,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n656 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(191,1),(277,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,6050027970967483,36028797018963968,18150083912902449,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(191,1),(277,1),(1031,1)] [1951] [23,3,3,5,3,3,3,0,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n655 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n657 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(191,1),(277,1),(1523,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,96781152514422241,576460752303423488,290343457543266723,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(191,1),(277,1),(1523,1),(1951,1)] [] [23,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n658 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(191,1),(277,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,3025961201117251,18014398509481984,9077883603351753,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(191,1),(277,1),(1523,1)] [1951] [23,5,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n657 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n659 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(191,1),(277,1),(1667,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,96786638533733677,576460752303423488,290359915601201031,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(191,1),(277,1),(1667,1),(1951,1)] [] [23,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n660 (hp : ∀ e ∈ ([(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,3026132727092647,18014398509481984,9078398181277941,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(103,1),(127,1),(191,1),(277,1),(1667,1)] [1951] [23,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n659 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n661 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,387191112094109569,2305843009213693952,1161573336282328707,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(191,1),(277,1),(1951,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n662 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,24211174726194927,144115188075855872,72633524178584781,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(127,1),(191,1),(277,1),(1951,1)] [2063] [23,5,3,3,29,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n661 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n663 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(191,1),(277,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,12105924058298659,72057594037927936,36317772174895977,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(191,1),(277,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n664 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,756987010916397,4503599627370496,2270961032749191,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(277,1)] [383,487,617,761,823,1031,1523,1667,1951,2063] [7,3,23,7,3,5,3,7,3,3,5,3,3,0,3,0,3,0,7,3,5,3,11,3,0,13,5,11,5,29,0,0,0,5,5,17,7,5,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n620 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n636 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n640 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n644 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n654 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n656 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n658 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n660 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n662 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n663 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n665 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,24724485917300508431,147573952589676412928,74173457751901525293,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(191,1),(487,1),(823,1),(3061,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n666 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,12366281587516196801,73786976294838206464,37098844762548590403,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(191,1),(487,1),(823,1),(1531,1)] [3061] [23,0,5,3,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n665 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n667 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(191,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,3093589711312020493,18446744073709551616,9280769133936061479,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(191,1),(383,1),(487,1),(823,1)] [1531] [3,23,5,7,3,0,3,3,5,5,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n666 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n668 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(127,1),(191,1),(487,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,1547663430758406161,9223372036854775808,4642990292275218483,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(127,1),(191,1),(487,1),(1531,1)] [] [23,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n669 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(127,1),(191,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,387168578693970973,2305843009213693952,1161505736081912919,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(127,1),(191,1),(383,1),(487,1)] [823,1531] [7,3,23,7,3,3,0,7,3,3,5,3,0,3,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n667 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n668 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n670 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(191,1),(823,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,49541304676065913673,295147905179352825856,148623914028197741019,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(191,1),(823,1),(1531,1),(1951,1)] [] [23,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n671 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(127,1),(191,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,1548959295356238203,9223372036854775808,4646877886068714609,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(127,1),(191,1),(823,1),(1531,1)] [1951] [23,5,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n670 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n672 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(191,1),(383,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,12393415866056985589,73786976294838206464,37180247598170956767,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(191,1),(383,1),(823,1),(1951,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n673 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(127,1),(191,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,387492756447706879,2305843009213693952,1162478269343120637,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(127,1),(191,1),(383,1),(823,1)] [1531,1951] [3,23,5,0,3,5,3,3,0,5,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n671 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n672 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n674 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(127,1),(191,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,6200187584003388953,36893488147419103232,18600562752010166859,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(127,1),(191,1),(1531,1),(1951,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n675 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(103,1),(127,1),(191,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,193855173051874283,1152921504606846976,581565519155622849,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(103,1),(127,1),(191,1),(1531,1)] [1951] [23,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n674 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n676 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(127,1),(191,1),(383,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,1551059336821226629,9223372036854775808,4653178010463679887,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(127,1),(191,1),(383,1),(1951,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n677 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(103,1),(127,1),(191,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,48495448255302319,288230376151711744,145486344765906957,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(103,1),(127,1),(191,1),(383,1)] [487,823,1531,1951] [7,3,23,3,0,7,3,3,5,3,3,0,3,0,3,0,3,5,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n669 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n673 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n675 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n676 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n678 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(191,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,6055489696929709,36028797018963968,18166469090789127,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(191,1),(487,1),(617,1)] [] [3,23,3,7,3,7,3,5,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n679 (hp : ∀ e ∈ ([(139,2),(43,1),(191,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,48399945936729253,288230376151711744,145199837810187759,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(191,1),(487,1),(761,1),(823,1)] [] [3,23,5,3,7,3,3,5,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n680 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(191,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,6057344388193333,36028797018963968,18172033164579999,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(191,1),(487,1),(761,1)] [823] [3,23,3,7,3,7,3,0,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n679 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n681 (hp : ∀ e ∈ ([(139,2),(127,1),(191,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,193666342362177007,1152921504606846976,580999027086531021,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(191,1),(487,1),(823,1),(1031,1)] [] [23,3,5,3,3,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n682 (hp : ∀ e ∈ ([(139,2),(43,1),(191,1),(487,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,96863492328040279,576460752303423488,290590476984120837,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(191,1),(487,1),(823,1),(1523,1)] [] [23,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n683 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,96868983014766763,576460752303423488,290606949044300289,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(1667,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n684 (hp : ∀ e ∈ ([(139,2),(127,1),(191,1),(487,1),(823,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,387520527927421111,2305843009213693952,1162561583782263333,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(191,1),(487,1),(823,1),(2063,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n685 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(127,1),(191,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,24231773195655513,144115188075855872,72695319586966539,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(127,1),(191,1),(487,1),(823,1)] [1031,1523,1667,2063] [3,23,5,7,3,3,5,3,5,11,3,5,5,0,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n681 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n682 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n683 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n684 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n686 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(191,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,24237707488826527,144115188075855872,72713122466479581,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(191,1),(487,1),(1031,1)] [] [3,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n687 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(191,1),(487,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,12122648493059719,72057594037927936,36367945479179157,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(191,1),(487,1),(1523,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n688 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(191,1),(487,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,12123335662844443,72057594037927936,36370006988533329,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(191,1),(487,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n689 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(103,1),(127,1),(191,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,3032652052433193,18014398509481984,9097956157299579,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(103,1),(127,1),(191,1),(487,1)] [617,761,823,1031,1523,1667] [7,3,7,3,7,3,3,5,0,3,3,5,3,11,13,5,5,0,0,0,5,5,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n678 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n680 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n685 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n686 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n687 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n688 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n690 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(127,1),(191,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,758490495919327,4503599627370496,2275471487757981,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(127,1),(191,1),(617,1)] [] [3,3,7,3,5,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n691 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(191,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,6062416226161159,36028797018963968,18187248678483477,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(191,1),(761,1),(823,1)] [] [3,5,3,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n692 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(103,1),(191,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,758722808377399,4503599627370496,2276168425132197,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(103,1),(191,1),(761,1)] [823] [3,3,7,3,0,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n691 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n693 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(191,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,24258001815385621,144115188075855872,72774005446156863,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(191,1),(823,1),(1031,1)] [] [5,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n694 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(191,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,12132798833697037,72057594037927936,36398396501091111,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(191,1),(823,1),(1523,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n695 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(191,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,12133486578851689,72057594037927936,36400459736555067,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(191,1),(823,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n696 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(127,1),(191,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,3035191303767939,18014398509481984,9105573911303817,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(127,1),(191,1),(823,1)] [1031,1523,1667] [3,5,3,5,3,5,11,5,5,0,7,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n693 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n694 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n695 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n697 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(127,1),(191,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,3035934613590181,18014398509481984,9107803840770543,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(127,1),(191,1),(1031,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n698 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(103,1),(191,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,1518442624387357,9007199254740992,4555327873162071,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(103,1),(191,1),(1523,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n699 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,1518528696988729,9007199254740992,4555586090966187,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(127,1),(191,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
