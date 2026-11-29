import OddAstra2Q43x61x103B010
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n770 (hp : ∀ e ∈ ([(139,2),(103,1),(257,1),(487,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,379340151310891,2251799813685248,1138020453932673,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(257,1),(487,1),(1523,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n771 (hp : ∀ e ∈ ([(3,1),(139,2),(103,1),(127,1),(257,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,94897306401477,562949953421312,284691919204431,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(103,1),(127,1),(257,1),(487,1)] [617,761,823,1523] [7,3,7,3,13,3,5,0,3,11,13,5,23,0,0,0,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n764 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n766 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n769 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n770 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n772 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(257,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,23734574144803,140737488355328,71203722434409,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(257,1),(617,1)] [] [3,3,13,5,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n773 (hp : ∀ e ∈ ([(139,2),(61,1),(257,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,189704245723051,1125899906842624,569112737169153,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(257,1),(761,1),(823,1)] [] [3,13,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n774 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(257,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,23741843632411,140737488355328,71225530897233,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(257,1),(761,1)] [823] [3,13,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n773 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n775 (hp : ∀ e ∈ ([(3,1),(139,2),(61,1),(127,1),(257,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,94976764284471,562949953421312,284930292853413,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(61,1),(127,1),(257,1),(823,1)] [] [3,13,5,3,11,7,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n776 (hp : ∀ e ∈ ([(3,1),(139,2),(61,1),(103,1),(127,1),(257,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨257,11886520925031,70368744177664,35659562775093,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(61,1),(103,1),(127,1),(257,1)] [277,383,487,617,761,823] [7,3,3,13,3,5,3,0,0,3,0,3,11,0,13,0,0,5,5,17,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n754 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n763 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n771 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n772 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n774 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n775 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n777 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(277,1),(487,1),(1531,1),(2467,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2467,386758660348362517,2305843009213693952,1160275981045087551,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(277,1),(487,1),(1531,1),(2467,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n778 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(277,1),(487,1),(617,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,96728858303583167,576460752303423488,290186574910749501,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(277,1),(487,1),(617,1),(1531,1)] [2467] [23,0,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2467 2 617 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n777 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n779 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(277,1),(383,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,24198009621340531,144115188075855872,72594028864021593,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(277,1),(383,1),(487,1),(617,1)] [1531] [3,23,3,7,3,3,0,3,5,5,3,3,5,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n778 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n780 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(487,1),(761,1),(823,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,1545751966549208009,9223372036854775808,4637255899647624027,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(487,1),(761,1),(823,1),(3061,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n781 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(487,1),(761,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,773128474611838439,4611686018427387904,2319385423835515317,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(487,1),(761,1),(823,1),(1531,1)] [3061] [23,0,5,17,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n780 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n782 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(383,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,193408364321576827,1152921504606846976,580225092964730481,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(383,1),(487,1),(761,1),(823,1)] [1531] [3,23,5,3,7,3,0,3,5,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n781 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n783 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(277,1),(487,1),(761,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,96758484671955479,576460752303423488,290275454015866437,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(277,1),(487,1),(761,1),(1531,1)] [] [23,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n784 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(277,1),(383,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,24205421051181547,144115188075855872,72616263153544641,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(277,1),(383,1),(487,1),(761,1)] [823,1531] [3,23,3,7,3,3,0,3,5,0,3,5,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n782 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n783 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n785 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(487,1),(823,1),(1031,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,3093577088905365941,18446744073709551616,9280731266716097823,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(487,1),(823,1),(1031,1),(1531,1)] [] [23,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n786 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(383,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,773899428511270513,4611686018427387904,2321698285533811539,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(383,1),(487,1),(823,1),(1031,1)] [1531] [23,3,5,3,0,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n785 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n787 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(487,1),(823,1),(1523,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,1547272886772444077,9223372036854775808,4641818660317332231,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(487,1),(823,1),(1523,1),(1531,1)] [] [23,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n788 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(383,1),(487,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,387070878924785161,2305843009213693952,1161212636774355483,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(383,1),(487,1),(823,1),(1523,1)] [1531] [23,5,3,0,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n787 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n789 (hp : ∀ e ∈ ([(43,1),(127,1),(277,1),(487,1),(823,1),(1531,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,1547360593611186569,9223372036854775808,4642081780833559707,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(277,1),(487,1),(823,1),(1531,1),(1667,1)] [] [23,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n790 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(487,1),(823,1),(1531,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,6190154737547788493,36893488147419103232,18570464212643365479,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(487,1),(823,1),(1531,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n791 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(127,1),(277,1),(487,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,387072206080302819,2305843009213693952,1161216618240908457,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(127,1),(277,1),(487,1),(823,1),(1531,1)] [1667,2063] [23,5,3,5,3,3,3,5,11,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n789 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n790 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n792 (hp : ∀ e ∈ ([(43,1),(127,1),(277,1),(383,1),(487,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,387092819956292917,2305843009213693952,1161278459868878751,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(277,1),(383,1),(487,1),(823,1),(1667,1)] [] [23,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n793 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(383,1),(487,1),(823,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,1548549486924103849,9223372036854775808,4645648460772311547,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(383,1),(487,1),(823,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n794 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(277,1),(487,1),(823,1),(2297,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2297,193578240227837051,1152921504606846976,580734720683511153,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(277,1),(487,1),(823,1),(2297,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n795 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(127,1),(277,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,96831257301604167,576460752303423488,290493771904812501,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(127,1),(277,1),(383,1),(487,1),(823,1)] [1031,1523,1531,1667,2063,2297] [3,23,5,7,3,0,3,5,5,3,5,11,3,5,0,11,0,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n786 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n788 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n791 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n792 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n793 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2297 1 1149 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n794 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n796 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(277,1),(487,1),(1031,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,387166998976005701,2305843009213693952,1161500996928017103,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(277,1),(487,1),(1031,1),(1531,1)] [] [23,3,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n797 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(277,1),(383,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,96854971004448193,576460752303423488,290564913013344579,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(277,1),(383,1),(487,1),(1031,1)] [1531] [23,3,3,0,3,5,3,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n796 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n798 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(277,1),(487,1),(1523,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,193644115841508797,1152921504606846976,580932347524526391,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(277,1),(487,1),(1523,1),(1531,1)] [] [23,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n799 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(277,1),(383,1),(487,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,48442649488764121,288230376151711744,145327948466292363,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(277,1),(383,1),(487,1),(1523,1)] [1531] [23,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n798 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n800 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(277,1),(487,1),(1531,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,193655092517560409,1152921504606846976,580965277552681227,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(277,1),(487,1),(1531,1),(1667,1)] [] [23,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n801 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(277,1),(487,1),(1531,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,774709523654218973,4611686018427387904,2324128570962656919,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(277,1),(487,1),(1531,1),(2063,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n802 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(127,1),(277,1),(487,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,48442815584776659,288230376151711744,145328446754329977,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(127,1),(277,1),(487,1),(1531,1)] [1667,2063] [23,3,5,3,3,3,5,11,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n800 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n801 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n803 (hp : ∀ e ∈ ([(43,1),(103,1),(127,1),(277,1),(383,1),(487,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,48445395450180037,288230376151711744,145336186350540111,false⟩ := by
  apply witness_split_prime _ [(43,1),(103,1),(127,1),(277,1),(383,1),(487,1),(1667,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n804 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(277,1),(383,1),(487,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,193803884754778489,1152921504606846976,581411654264335467,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(277,1),(383,1),(487,1),(2063,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n805 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(127,1),(277,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,12118614218791287,72057594037927936,36355842656373861,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(127,1),(277,1),(383,1),(487,1)] [617,761,823,1031,1523,1531,1667,2063] [7,3,23,7,3,3,0,7,3,5,3,5,3,0,3,3,5,3,11,3,13,5,11,0,0,0,5,5,0,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n779 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n784 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n795 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n797 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n799 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n802 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n803 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n804 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n806 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(277,1),(617,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,387511298871233591,2305843009213693952,1162533896613700773,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(277,1),(617,1),(1531,1),(1951,1)] [] [23,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n807 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(277,1),(617,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,12115935023652101,72057594037927936,36347805070956303,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(277,1),(617,1),(1531,1)] [1951] [23,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n806 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n808 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(127,1),(277,1),(383,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,3030962190763393,18014398509481984,9092886572290179,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(127,1),(277,1),(383,1),(617,1)] [1531] [3,3,3,0,3,5,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n807 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n809 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(761,1),(823,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,3097276496853586847,18446744073709551616,9291829490560760541,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(761,1),(823,1),(1531,1),(1951,1)] [] [23,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n810 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(277,1),(761,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,96839500926739517,576460752303423488,290518502780218551,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(277,1),(761,1),(823,1),(1531,1)] [1951] [23,5,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n809 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n811 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(383,1),(761,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,774824884581922771,4611686018427387904,2324474653745768313,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(383,1),(761,1),(823,1),(1951,1)] [] [23,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n812 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(277,1),(383,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,24225688344181081,144115188075855872,72677065032543243,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(277,1),(383,1),(761,1),(823,1)] [1531,1951] [3,23,5,3,0,3,3,0,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n810 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n811 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n813 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(277,1),(761,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,387629986848018767,2305843009213693952,1162889960544056301,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(277,1),(761,1),(1531,1),(1951,1)] [] [23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n814 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(277,1),(761,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,12119645924002637,72057594037927936,36358937772007911,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(277,1),(761,1),(1531,1)] [1951] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n813 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n815 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(277,1),(383,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,3031890521811241,18014398509481984,9095671565433723,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(277,1),(383,1),(761,1)] [823,1531] [3,3,3,0,3,0,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n812 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n814 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n816 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(823,1),(1031,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,12393365298674268893,73786976294838206464,37180095896022806679,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(823,1),(1031,1),(1531,1),(1951,1)] [] [23,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n817 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(277,1),(823,1),(1031,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,387491175407037623,2305843009213693952,1162473526221112869,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(277,1),(823,1),(1031,1),(1531,1)] [1951] [23,3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n816 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n818 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(383,1),(823,1),(1031,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,3100365061653981049,18446744073709551616,9301095184961943147,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(383,1),(823,1),(1031,1),(1951,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n819 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(277,1),(383,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,96936068047612939,576460752303423488,290808204142838817,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(277,1),(383,1),(823,1),(1031,1)] [1531,1951] [5,0,3,3,0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n817 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n818 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n820 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(823,1),(1523,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,6198623002244432021,36893488147419103232,18595869006733296063,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(823,1),(1523,1),(1531,1),(1951,1)] [] [23,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n821 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(277,1),(823,1),(1523,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,193806254811332831,1152921504606846976,581418764433998493,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(277,1),(823,1),(1523,1),(1531,1)] [1951] [23,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n820 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n822 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(383,1),(823,1),(1523,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,1550667935897855953,9223372036854775808,4652003807693567859,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(383,1),(823,1),(1523,1),(1951,1)] [] [23] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n823 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(277,1),(383,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,48483210707211283,288230376151711744,145449632121633849,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(277,1),(383,1),(823,1),(1523,1)] [1531,1951] [5,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n821 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n822 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n824 (hp : ∀ e ∈ ([(43,1),(127,1),(277,1),(823,1),(1531,1),(1667,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,6198974369887936337,36893488147419103232,18596923109663809011,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(277,1),(823,1),(1531,1),(1667,1),(1951,1)] [] [23,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n825 (hp : ∀ e ∈ ([(43,1),(61,1),(127,1),(277,1),(823,1),(1531,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,193817240678197907,1152921504606846976,581451722034593721,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(127,1),(277,1),(823,1),(1531,1),(1667,1)] [1951] [23,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n824 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n826 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(823,1),(1531,1),(1951,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,24798751320237649589,147573952589676412928,74396253960712948767,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(823,1),(1531,1),(1951,1),(2063,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n827 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(127,1),(277,1),(823,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,1550673252695422587,9223372036854775808,4652019758086267761,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(127,1),(277,1),(823,1),(1531,1),(1951,1)] [2063] [23,5,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n826 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n828 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(277,1),(823,1),(1531,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,775358190945410879,4611686018427387904,2326074572836232637,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(277,1),(823,1),(1531,1),(2063,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n829 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(127,1),(277,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,48483376942296657,288230376151711744,145450130826889971,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(127,1),(277,1),(823,1),(1531,1)] [1667,1951,2063] [23,5,3,0,5,11,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n825 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n827 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n828 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n830 (hp : ∀ e ∈ ([(43,1),(61,1),(127,1),(277,1),(383,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,48485958967831351,288230376151711744,145457876903494053,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(127,1),(277,1),(383,1),(823,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n831 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(383,1),(823,1),(1951,1),(2063,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2063,6203737266917713777,36893488147419103232,18611211800753141331,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(383,1),(823,1),(1951,1),(2063,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n832 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(127,1),(277,1),(383,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,387921525657966591,2305843009213693952,1163764576973899773,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(127,1),(277,1),(383,1),(823,1),(1951,1)] [2063] [23,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2063 4 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n831 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n833 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(127,1),(277,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,12128761181515101,72057594037927936,36386283544545303,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(127,1),(277,1),(383,1),(823,1)] [1031,1523,1531,1667,1951] [3,5,0,3,5,3,3,0,5,11,5,11,0,7,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n819 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n823 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n829 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n830 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n832 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n834 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(277,1),(1031,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,48495250385084903,288230376151711744,145485751155254709,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(277,1),(1031,1),(1531,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n835 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(277,1),(383,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,12131731481049979,72057594037927936,36395194443149937,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(277,1),(383,1),(1031,1)] [1531] [0,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n834 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n836 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(277,1),(1523,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,24255217795342991,144115188075855872,72765653386028973,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(277,1),(1523,1),(1531,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n837 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(277,1),(383,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,6067765131036163,36028797018963968,18203295393108489,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(277,1),(383,1),(1523,1)] [1531] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n836 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n838 (hp : ∀ e ∈ ([(43,1),(61,1),(103,1),(127,1),(277,1),(1531,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,24256592697271427,144115188075855872,72769778091814281,false⟩ := by
  apply witness_split_prime _ [(43,1),(61,1),(103,1),(127,1),(277,1),(1531,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n839 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(103,1),(127,1),(277,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,6067785935670177,36028797018963968,18203357807010531,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(103,1),(127,1),(277,1),(1531,1)] [1667] [3,5,11,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n838 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
