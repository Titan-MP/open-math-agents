import OddAstra2Q43x61x103B011
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n840 (hp : ∀ e ∈ ([(43,1),(61,1),(103,1),(127,1),(277,1),(383,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,6068109081028711,36028797018963968,18204327243086133,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(103,1),(127,1),(277,1),(383,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n841 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(103,1),(127,1),(277,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,1517937304612461,9007199254740992,4553811913837383,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(103,1),(127,1),(277,1),(383,1)] [487,617,761,823,1031,1523,1531,1667] [7,3,3,0,7,3,3,5,3,0,3,0,3,3,5,3,11,13,5,11,0,0,0,5,17,7,5,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n805 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n808 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n815 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n833 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n835 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n837 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n839 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n840 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n842 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(487,1),(617,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,378583608927451,2251799813685248,1135750826782353,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(487,1),(617,1),(761,1)] [] [3,3,3,7,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n843 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(487,1),(617,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,1514855056141969,9007199254740992,4544565168425907,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(487,1),(617,1),(1031,1)] [] [3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n844 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(487,1),(617,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,757664699601193,4503599627370496,2272994098803579,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(487,1),(617,1),(1523,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n845 (hp : ∀ e ∈ ([(43,1),(127,1),(277,1),(487,1),(617,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,757707647665621,4503599627370496,2273122942996863,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(277,1),(487,1),(617,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n846 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(127,1),(277,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,189540545336871,1125899906842624,568621636010613,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(127,1),(277,1),(487,1),(617,1)] [761,1031,1523,1667] [3,3,7,3,5,3,5,11,13,5,11,0,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n842 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n843 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n844 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n845 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n847 (hp : ∀ e ∈ ([(139,1),(277,1),(487,1),(761,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,12107840404125673,72057594037927936,36323521212377019,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(487,1),(761,1),(823,1),(1031,1)] [] [5,3,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n848 (hp : ∀ e ∈ ([(43,1),(277,1),(487,1),(761,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,6056159124745357,36028797018963968,18168477374236071,false⟩ := by
  apply witness_split_prime _ [(43,1),(277,1),(487,1),(761,1),(823,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n849 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(277,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,1514948023406607,9007199254740992,4544844070219821,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(277,1),(487,1),(761,1),(823,1)] [1031,1667] [3,5,3,7,3,3,5,11,5,11,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n847 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n848 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n850 (hp : ∀ e ∈ ([(139,1),(103,1),(277,1),(487,1),(761,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,1515319029920953,9007199254740992,4545957089762859,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(277,1),(487,1),(761,1),(1031,1)] [] [3,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n851 (hp : ∀ e ∈ ([(43,1),(103,1),(277,1),(487,1),(761,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,757939720350877,4503599627370496,2273819161052631,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(277,1),(487,1),(761,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n852 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(277,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,189598598312127,1125899906842624,568795794936381,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(277,1),(487,1),(761,1)] [823,1031,1667] [3,3,7,3,0,3,5,11,13,5,11,5,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n849 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n850 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n851 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n853 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(487,1),(773,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,1514978887488413,9007199254740992,4544936662465239,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(487,1),(773,1),(823,1)] [] [3,5,3,7,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n854 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(277,1),(487,1),(773,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨773,189602461010093,1125899906842624,568807383030279,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(277,1),(487,1),(773,1)] [823] [3,3,7,3,5,0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n853 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n855 (hp : ∀ e ∈ ([(139,1),(277,1),(487,1),(823,1),(1031,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,24231591242422339,144115188075855872,72694773727267017,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(487,1),(823,1),(1031,1),(1523,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n856 (hp : ∀ e ∈ ([(127,1),(277,1),(487,1),(823,1),(1031,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,24232964805084583,144115188075855872,72698894415253749,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(487,1),(823,1),(1031,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n857 (hp : ∀ e ∈ ([(3,1),(139,1),(127,1),(277,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,6061875419148333,36028797018963968,18185626257444999,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(127,1),(277,1),(487,1),(823,1),(1031,1)] [1523,1667] [5,3,11,5,11,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n855 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n856 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n858 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(277,1),(487,1),(823,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,96999806052346733,576460752303423488,290999418157040199,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(277,1),(487,1),(823,1),(1151,1)] [] [5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n859 (hp : ∀ e ∈ ([(43,1),(277,1),(487,1),(823,1),(1523,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,12120276408655951,72057594037927936,36360829225967853,false⟩ := by
  apply witness_split_prime _ [(43,1),(277,1),(487,1),(823,1),(1523,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n860 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(277,1),(487,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,3031886780089701,18014398509481984,9095660340269103,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(277,1),(487,1),(823,1),(1523,1)] [1667] [5,5,11,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n859 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n861 (hp : ∀ e ∈ ([(3,1),(43,1),(127,1),(277,1),(487,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,3032058641955297,18014398509481984,9096175925865891,false⟩ := by
  apply witness_split_prime _ [(3,1),(43,1),(127,1),(277,1),(487,1),(823,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n862 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(127,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,758469378341547,4503599627370496,2275408135024641,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(127,1),(277,1),(487,1),(823,1)] [1031,1151,1523,1667] [3,5,7,3,5,5,11,5,11,0,0,7,0,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n857 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n858 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n860 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n861 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n863 (hp : ∀ e ∈ ([(139,1),(103,1),(277,1),(487,1),(1031,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,3032629280643379,18014398509481984,9097887841930137,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(277,1),(487,1),(1031,1),(1523,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n864 (hp : ∀ e ∈ ([(103,1),(127,1),(277,1),(487,1),(1031,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,3032801184597463,18014398509481984,9098403553792389,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(277,1),(487,1),(1031,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n865 (hp : ∀ e ∈ ([(3,1),(139,1),(103,1),(127,1),(277,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,758655125361213,4503599627370496,2275965376083639,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(103,1),(127,1),(277,1),(487,1),(1031,1)] [1523,1667] [3,3,11,5,11,0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n863 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n864 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n866 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(277,1),(487,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,12139708412383613,72057594037927936,36419125237150839,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(277,1),(487,1),(1151,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n867 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(277,1),(487,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,379446340643061,2251799813685248,1138339021929183,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(277,1),(487,1),(1523,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n868 (hp : ∀ e ∈ ([(3,1),(43,1),(103,1),(127,1),(277,1),(487,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,379467849479217,2251799813685248,1138403548437651,false⟩ := by
  apply witness_split_prime _ [(3,1),(43,1),(103,1),(127,1),(277,1),(487,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n869 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(103,1),(127,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,94923871165467,562949953421312,284771613496401,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(103,1),(127,1),(277,1),(487,1)] [617,761,773,823,1031,1151,1523,1667] [7,3,7,7,3,3,5,0,3,3,5,3,11,13,5,11,0,0,0,5,5,0,7,0,5,0,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n846 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n852 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 773 1 387 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n854 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n862 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n865 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n866 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n867 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n868 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n870 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(277,1),(617,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,47420123500153,281474976710656,142260370500459,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(277,1),(617,1),(761,1)] [] [3,3,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n871 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(277,1),(617,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,189745705184107,1125899906842624,569237115552321,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(277,1),(617,1),(1031,1)] [] [3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n872 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(127,1),(277,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,23741218204413,140737488355328,71223654613239,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(127,1),(277,1),(617,1)] [761,1031] [3,3,3,5,3,3,5,11,13,0,17,7,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n870 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n871 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n873 (hp : ∀ e ∈ ([(139,1),(61,1),(277,1),(761,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,1516587812426419,9007199254740992,4549763437279257,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(277,1),(761,1),(823,1),(1031,1)] [] [3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n874 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(277,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,189757349954421,1125899906842624,569272049863263,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(277,1),(761,1),(823,1)] [1031] [3,3,3,3,5,11,5,7,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n873 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n875 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(277,1),(761,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,189803820996259,1125899906842624,569411462988777,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(277,1),(761,1),(1031,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n876 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(103,1),(277,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,23748489726981,140737488355328,71245469180943,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(103,1),(277,1),(761,1)] [823,1031] [3,3,0,3,5,11,13,5,7,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n874 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n875 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n877 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(277,1),(773,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,189761215886639,1125899906842624,569283647659917,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(277,1),(773,1),(823,1)] [] [3,3,5,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n878 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(277,1),(773,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨773,23748973555679,140737488355328,71246920667037,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(277,1),(773,1)] [823] [3,3,5,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n877 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n879 (hp : ∀ e ∈ ([(139,1),(61,1),(277,1),(823,1),(1031,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,3035168512911217,18014398509481984,9105505538733651,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(277,1),(823,1),(1031,1),(1523,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n880 (hp : ∀ e ∈ ([(3,1),(139,1),(61,1),(127,1),(277,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,759290350242399,4503599627370496,2277871050727197,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(61,1),(127,1),(277,1),(823,1),(1031,1)] [1523] [3,11,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n879 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n881 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(277,1),(823,1),(1097,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1097,189833654583773,1125899906842624,569500963751319,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(277,1),(823,1),(1097,1)] [] [3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n882 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(277,1),(823,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,12149873037357599,72057594037927936,36449619112072797,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(277,1),(823,1),(1151,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n883 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(277,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,379764052536903,2251799813685248,1139292157610709,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(277,1),(823,1),(1523,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n884 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(61,1),(127,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,95003351291241,562949953421312,285010053873723,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(61,1),(127,1),(277,1),(823,1)] [1031,1097,1151,1523] [3,3,5,3,5,11,5,0,7,0,7,0,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n880 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1097 1 549 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n881 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n882 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n883 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n885 (hp : ∀ e ∈ ([(3,1),(139,1),(61,1),(103,1),(127,1),(277,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,95026617345039,562949953421312,285079852035117,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(61,1),(103,1),(127,1),(277,1),(1031,1)] [] [3,11,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n886 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(277,1),(1097,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1097,23758039395053,140737488355328,71274118185159,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(277,1),(1097,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n887 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(127,1),(277,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,1520579493132239,9007199254740992,4561738479396717,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(127,1),(277,1),(1151,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n888 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(61,1),(103,1),(127,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,11889848339001,70368744177664,35669545017003,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(61,1),(103,1),(127,1),(277,1)] [383,487,617,761,773,823,1031,1097,1151] [7,3,7,3,3,5,3,0,0,3,7,3,5,3,11,0,13,0,0,5,5,17,7,5,0,7,7,5,0,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n841 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n869 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n872 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n876 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 773 1 387 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n878 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n884 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n885 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1097 1 549 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n886 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n887 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n889 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(487,1),(617,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,48539029979054369,288230376151711744,145617089937163107,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(487,1),(617,1),(1531,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n890 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(383,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,12142683528398317,72057594037927936,36428050585194951,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(383,1),(487,1),(617,1)] [1531] [3,3,7,3,0,5,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n889 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n891 (hp : ∀ e ∈ ([(139,2),(43,1),(487,1),(761,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,387959776068756473,2305843009213693952,1163879328206269419,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(487,1),(761,1),(823,1),(1531,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n892 (hp : ∀ e ∈ ([(139,2),(43,1),(383,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,97053294731765989,576460752303423488,291159884195297967,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(383,1),(487,1),(761,1),(823,1)] [1531] [3,5,3,7,0,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n891 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n893 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(487,1),(761,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,48553896640439753,288230376151711744,145661689921319259,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(487,1),(761,1),(1531,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n894 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(383,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,12146402621351029,72057594037927936,36439207864053087,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(383,1),(487,1),(761,1)] [823,1531] [3,3,7,3,0,0,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n892 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n893 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n895 (hp : ∀ e ∈ ([(139,2),(127,1),(487,1),(823,1),(1031,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,1552372618620382187,9223372036854775808,4657117855861146561,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(487,1),(823,1),(1031,1),(1531,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n896 (hp : ∀ e ∈ ([(139,2),(127,1),(383,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,388346644632009391,2305843009213693952,1165039933896028173,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(383,1),(487,1),(823,1),(1031,1)] [1531] [5,0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n895 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n897 (hp : ∀ e ∈ ([(139,2),(43,1),(487,1),(823,1),(1523,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,776429354734186739,4611686018427387904,2329288064202560217,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(487,1),(823,1),(1523,1),(1531,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n898 (hp : ∀ e ∈ ([(139,2),(43,1),(383,1),(487,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,194234123359368727,1152921504606846976,582702370078106181,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(383,1),(487,1),(823,1),(1523,1)] [1531] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n897 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n899 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(487,1),(823,1),(1531,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,776473366469151383,4611686018427387904,2329420099407454149,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(487,1),(823,1),(1531,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n900 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(127,1),(487,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,194234789332715133,1152921504606846976,582704367998145399,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(127,1),(487,1),(823,1),(1531,1)] [1667] [5,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n899 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n901 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(383,1),(487,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,194245133479872619,1152921504606846976,582735400439617857,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(383,1),(487,1),(823,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n902 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(127,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,48590414313801369,288230376151711744,145771242941404107,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(127,1),(383,1),(487,1),(823,1)] [1031,1523,1531,1667] [3,5,7,0,5,5,11,5,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n896 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n898 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n900 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n901 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n903 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(487,1),(1031,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,194282356886876507,1152921504606846976,582847070660629521,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(487,1),(1031,1),(1531,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n904 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(383,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,48602313969741151,288230376151711744,145806941909223453,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(383,1),(487,1),(1031,1)] [1531] [0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n903 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n905 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(383,1),(487,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,24308766349957447,144115188075855872,72926299049872341,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(383,1),(487,1),(1523,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n906 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(127,1),(487,1),(1531,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,97177104187512263,576460752303423488,291531312562536789,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(127,1),(487,1),(1531,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n907 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(103,1),(127,1),(487,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,24308849697776013,144115188075855872,72926549093328039,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(103,1),(127,1),(487,1),(1531,1)] [1667] [3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n906 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n908 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(103,1),(127,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,6081181864303209,36028797018963968,18243545592909627,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(103,1),(127,1),(383,1),(487,1)] [617,761,823,1031,1523,1531] [7,3,7,3,0,3,5,0,3,5,3,11,13,5,0,0,0,5,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n890 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n894 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n902 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n904 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n905 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n907 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n909 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(127,1),(383,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,1520952146267551,9007199254740992,4562856438802653,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(127,1),(383,1),(617,1)] [] [3,3,3,5,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
