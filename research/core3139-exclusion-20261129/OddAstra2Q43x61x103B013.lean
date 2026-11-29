import OddAstra2Q43x61x103B012
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n910 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(383,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,12156572851412167,72057594037927936,36469718554236501,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(383,1),(761,1),(823,1)] [] [3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n911 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(103,1),(383,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,1521417987479287,9007199254740992,4564253962437861,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(103,1),(383,1),(761,1)] [823] [3,3,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n910 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n912 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(383,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,48643008875877973,288230376151711744,145929026627633919,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(383,1),(823,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n913 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(127,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,6086273661482307,36028797018963968,18258820984446921,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(127,1),(383,1),(823,1)] [1031] [3,5,3,5,11,7,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n912 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n914 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(127,1),(383,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,6087764172801253,36028797018963968,18263292518403759,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(127,1),(383,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n915 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(103,1),(127,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,761708611339827,4503599627370496,2285125834019481,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(103,1),(127,1),(383,1)] [487,617,761,823,1031] [7,3,3,3,5,3,0,0,3,3,3,11,13,0,0,5,17,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n908 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n909 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n911 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n913 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n914 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n916 (hp : ∀ e ∈ ([(139,2),(43,1),(487,1),(617,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,189975168378757,1125899906842624,569925505136271,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(487,1),(617,1),(761,1)] [] [3,3,7,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n917 (hp : ∀ e ∈ ([(139,2),(127,1),(487,1),(617,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,760161923479183,4503599627370496,2280485770437549,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(487,1),(617,1),(1031,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n918 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(127,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,95112403616697,562949953421312,285337210850091,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(127,1),(487,1),(617,1)] [761,1031] [3,3,7,5,3,11,13,0,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n916 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n917 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n919 (hp : ∀ e ∈ ([(139,2),(487,1),(761,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,6075775509651511,36028797018963968,18227326528954533,false⟩ := by
  apply witness_split_prime _ [(139,2),(487,1),(761,1),(823,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n920 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,760208574922449,4503599627370496,2280625724767347,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(487,1),(761,1),(823,1)] [1031] [3,7,5,11,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n919 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n921 (hp : ∀ e ∈ ([(139,2),(103,1),(487,1),(761,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,760394747866471,4503599627370496,2281184243599413,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(487,1),(761,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n922 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(103,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,95141534893089,562949953421312,285424604679267,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(103,1),(487,1),(761,1)] [823,1031] [3,7,0,11,13,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n920 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n921 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n923 (hp : ∀ e ∈ ([(139,2),(127,1),(487,1),(773,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,760224062674691,4503599627370496,2280672188024073,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(487,1),(773,1),(823,1)] [] [3,7,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n924 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(487,1),(773,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨773,95143473214451,562949953421312,285430419643353,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(487,1),(773,1)] [823] [3,7,5,0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n923 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n925 (hp : ∀ e ∈ ([(3,1),(139,2),(127,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,3041879722966131,18014398509481984,9125639168898393,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(127,1),(487,1),(823,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n926 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(487,1),(823,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,48674992928794931,288230376151711744,146024978786384793,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(487,1),(823,1),(1151,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n927 (hp : ∀ e ∈ ([(3,2),(139,2),(43,1),(127,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,380603767471029,2251799813685248,1141811302413087,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,2),(43,1),(127,1),(487,1),(823,1)] [1031,1151] [3,7,5,5,11,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n925 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n926 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n928 (hp : ∀ e ∈ ([(3,1),(139,2),(103,1),(127,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,380696976264291,2251799813685248,1142090928792873,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(103,1),(127,1),(487,1),(1031,1)] [] [11,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n929 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(127,1),(487,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,6091767037261091,36028797018963968,18275301111783273,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(127,1),(487,1),(1151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n930 (hp : ∀ e ∈ ([(3,2),(139,2),(43,1),(103,1),(127,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,47633278310469,281474976710656,142899834931407,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,2),(43,1),(103,1),(127,1),(487,1)] [617,761,773,823,1031,1151] [7,3,7,3,5,0,3,3,11,13,0,0,5,5,0,7,5,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n918 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n922 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 773 1 387 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n924 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n927 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n928 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n929 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n931 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(617,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,23795657640871,140737488355328,71386972922613,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(617,1),(761,1)] [] [3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n932 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(617,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,95215353864949,562949953421312,285646061594847,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(617,1),(1031,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n933 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(127,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,11913463286691,70368744177664,35740389860073,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(127,1),(617,1)] [761,1031] [3,5,3,3,11,13,0,17,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n931 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n932 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n934 (hp : ∀ e ∈ ([(139,2),(61,1),(761,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,761031429340333,4503599627370496,2283094288020999,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(761,1),(823,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n935 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,95221197269547,562949953421312,285663591808641,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(761,1),(823,1)] [1031] [3,3,11,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n934 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n936 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(761,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,95244516673213,562949953421312,285733550019639,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(761,1),(1031,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n937 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(103,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,11917112173467,70368744177664,35751336520401,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(103,1),(761,1)] [823,1031] [3,0,3,11,13,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n935 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n936 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n938 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(773,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,95223137213873,562949953421312,285669411641619,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(773,1),(823,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n939 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(127,1),(773,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨773,11917354961153,70368744177664,35752064883459,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(127,1),(773,1)] [823] [0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n938 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n940 (hp : ∀ e ∈ ([(3,1),(139,2),(61,1),(127,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,381015735320193,2251799813685248,1143047205960579,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(61,1),(127,1),(823,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n941 (hp : ∀ e ∈ ([(139,2),(43,1),(127,1),(823,1),(1097,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1097,95259487318211,562949953421312,285778461954633,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(127,1),(823,1),(1097,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n942 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(127,1),(823,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,6096867697446593,36028797018963968,18290603092339779,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(127,1),(823,1),(1151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n943 (hp : ∀ e ∈ ([(3,2),(139,2),(43,1),(61,1),(127,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,47673161839287,281474976710656,143019485517861,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,2),(43,1),(61,1),(127,1),(823,1)] [1031,1097,1151] [3,5,3,11,0,7,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n940 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1097 1 549 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n941 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n942 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n944 (hp : ∀ e ∈ ([(3,1),(139,2),(61,1),(103,1),(127,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,47684836862673,281474976710656,143054510588019,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(61,1),(103,1),(127,1),(1031,1)] [] [11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n945 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(127,1),(1097,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1097,11921904245171,70368744177664,35765712735513,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(127,1),(1097,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n946 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(103,1),(127,1),(1151,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1151,763034474893073,4503599627370496,2289103424679219,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(103,1),(127,1),(1151,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n947 (hp : ∀ e ∈ ([(3,2),(139,2),(43,1),(61,1),(103,1),(127,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨127,5966385989607,35184372088832,17899157968821,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,2),(43,1),(61,1),(103,1),(127,1)] [191,257,277,383,487,617,761,773,823,1031,1097,1151] [3,7,3,11,3,5,5,3,0,3,0,3,3,7,3,0,3,11,0,0,13,0,0,5,17,0,5,0,7,11,7,5,0,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 191 6 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n700 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 257 1 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n776 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n888 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n915 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n930 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n933 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n937 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 773 1 387 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n939 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n943 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n944 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1097 1 549 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n945 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1151 7 9 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n946 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n948 (hp : ∀ e ∈ ([(139,1),(191,1),(257,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,757512591805561,4503599627370496,2272537775416683,false⟩ := by
  apply witness_split_prime _ [(139,1),(191,1),(257,1),(277,1),(487,1),(823,1)] [] [3,5,7,3,13,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n949 (hp : ∀ e ∈ ([(139,1),(103,1),(191,1),(257,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,94804127528521,562949953421312,284412382585563,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(191,1),(257,1),(277,1),(487,1)] [823] [7,3,7,7,3,3,13,7,3,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n948 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n950 (hp : ∀ e ∈ ([(139,1),(61,1),(191,1),(257,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,94883507392483,562949953421312,284650522177449,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(191,1),(257,1),(277,1),(823,1)] [] [3,3,13,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n951 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(191,1),(257,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,11874849649363,70368744177664,35624548948089,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(191,1),(257,1),(277,1)] [487,823] [7,3,7,3,3,13,3,7,3,0,0,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n949 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n950 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n952 (hp : ∀ e ∈ ([(139,2),(191,1),(257,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,380123647151527,2251799813685248,1140370941454581,false⟩ := by
  apply witness_split_prime _ [(139,2),(191,1),(257,1),(487,1),(823,1)] [] [3,7,13,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n953 (hp : ∀ e ∈ ([(139,2),(103,1),(191,1),(257,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,47573190348247,281474976710656,142719571044741,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(191,1),(257,1),(487,1)] [823] [7,3,7,3,13,7,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n952 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n954 (hp : ∀ e ∈ ([(139,2),(61,1),(191,1),(257,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,47613023565181,281474976710656,142839070695543,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(191,1),(257,1),(823,1)] [] [3,13,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n955 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(191,1),(257,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨257,5958859571341,35184372088832,17876578714023,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(191,1),(257,1)] [277,487,823] [7,3,3,7,3,0,0,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n951 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n953 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n954 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n956 (hp : ∀ e ∈ ([(139,1),(43,1),(191,1),(277,1),(487,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,194044071814535009,1152921504606846976,582132215443605027,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(191,1),(277,1),(487,1),(823,1),(1531,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n957 (hp : ∀ e ∈ ([(139,1),(43,1),(191,1),(277,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,48542703791617837,288230376151711744,145628111374853511,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(191,1),(277,1),(383,1),(487,1),(823,1)] [1531] [3,5,7,0,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n956 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n958 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(191,1),(277,1),(487,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,24284981041187249,144115188075855872,72854943123561747,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(191,1),(277,1),(487,1),(1531,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n959 (hp : ∀ e ∈ ([(139,1),(43,1),(103,1),(191,1),(277,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,6075210802596157,36028797018963968,18225632407788471,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(103,1),(191,1),(277,1),(383,1),(487,1)] [823,1531] [7,3,7,3,0,7,3,7,3,0,3,5,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n957 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n958 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n960 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(191,1),(277,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,6080297600182111,36028797018963968,18240892800546333,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(191,1),(277,1),(383,1),(823,1)] [] [3,3,3,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n961 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(103,1),(191,1),(277,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,760960696013071,4503599627370496,2282882088039213,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(103,1),(191,1),(277,1),(383,1)] [487,823] [7,3,3,7,3,7,3,0,0,3,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n959 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n960 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n962 (hp : ∀ e ∈ ([(139,1),(43,1),(191,1),(277,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,95019013541581,562949953421312,285057040624743,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(191,1),(277,1),(487,1),(617,1)] [] [3,3,7,3,7,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n963 (hp : ∀ e ∈ ([(139,1),(191,1),(277,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,3038892926659663,18014398509481984,9116678779978989,false⟩ := by
  apply witness_split_prime _ [(139,1),(191,1),(277,1),(487,1),(823,1),(1031,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n964 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(191,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,380230055809017,2251799813685248,1140690167427051,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(191,1),(277,1),(487,1),(823,1)] [1031] [3,7,3,5,11,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n963 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n965 (hp : ∀ e ∈ ([(139,1),(103,1),(191,1),(277,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,380323173081343,2251799813685248,1140969519244029,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(191,1),(277,1),(487,1),(1031,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n966 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(191,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,47586507592137,281474976710656,142759522776411,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(191,1),(277,1),(487,1)] [617,823,1031] [7,3,7,7,3,7,0,3,3,11,13,5,0,5,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n962 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n964 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n965 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n967 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(191,1),(277,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,11901765556543,70368744177664,35705296669629,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(191,1),(277,1),(617,1)] [] [3,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n968 (hp : ∀ e ∈ ([(139,1),(61,1),(191,1),(277,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,380641619150389,2251799813685248,1141924857451167,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(191,1),(277,1),(823,1),(1031,1)] [] [3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n969 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(191,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,47626351959651,281474976710656,142879055878953,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(191,1),(277,1),(823,1)] [1031] [3,3,3,11,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n968 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n970 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(191,1),(277,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,47638015519429,281474976710656,142914046558287,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(191,1),(277,1),(1031,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n971 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(103,1),(191,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,5960527645011,35184372088832,17881582935033,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(103,1),(191,1),(277,1)] [383,487,617,823,1031] [7,3,7,3,3,7,3,0,0,3,7,3,3,11,0,13,0,5,17,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n961 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n966 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n967 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n969 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n970 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n972 (hp : ∀ e ∈ ([(139,2),(43,1),(191,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,24358974104819059,144115188075855872,73076922314457177,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(191,1),(383,1),(487,1),(823,1)] [] [3,7,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n973 (hp : ∀ e ∈ ([(139,2),(43,1),(103,1),(191,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,3048571485779299,18014398509481984,9145714457337897,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(103,1),(191,1),(383,1),(487,1)] [823] [7,3,7,3,7,0,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n972 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n974 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(191,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,3051124066517377,18014398509481984,9153372199552131,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(191,1),(383,1),(823,1)] [] [3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n975 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(103,1),(191,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,381853923270097,2251799813685248,1145561769810291,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(103,1),(191,1),(383,1)] [487,823] [7,3,3,7,3,0,0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n973 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n974 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n976 (hp : ∀ e ∈ ([(139,2),(43,1),(191,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,47681021235667,281474976710656,143043063707001,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(191,1),(487,1),(617,1)] [] [7,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n977 (hp : ∀ e ∈ ([(139,2),(191,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,1524931829623441,9007199254740992,4574795488870323,false⟩ := by
  apply witness_split_prime _ [(139,2),(191,1),(487,1),(823,1),(1031,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n978 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(191,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,190801363745319,1125899906842624,572404091235957,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(191,1),(487,1),(823,1)] [1031] [3,7,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n977 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n979 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(103,1),(191,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,23879150019159,140737488355328,71637450057477,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(103,1),(191,1),(487,1)] [617,823] [7,7,7,0,3,3,13,0,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n976 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n978 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
