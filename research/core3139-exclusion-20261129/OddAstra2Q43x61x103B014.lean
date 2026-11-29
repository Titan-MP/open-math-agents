import OddAstra2Q43x61x103B013
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n980 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(191,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,5972366109601,35184372088832,17917098328803,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(191,1),(617,1)] [] [7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n981 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(191,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,23899144124157,140737488355328,71697432372471,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(191,1),(823,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n982 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(103,1),(191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨191,2991022897677,17592186044416,8973068693031,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(103,1),(191,1)] [257,277,383,487,617,823] [3,7,3,7,5,3,0,3,0,7,3,0,3,0,13,0,5,17,0,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 257 1 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n955 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n971 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n975 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n979 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n980 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n981 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n983 (hp : ∀ e ∈ ([(139,1),(257,1),(277,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,1518991218123193,9007199254740992,4556973654369579,false⟩ := by
  apply witness_split_prime _ [(139,1),(257,1),(277,1),(383,1),(487,1),(823,1)] [] [3,7,3,13,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n984 (hp : ∀ e ∈ ([(139,1),(103,1),(257,1),(277,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,190104611745673,1125899906842624,570313835237019,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(257,1),(277,1),(383,1),(487,1)] [823] [7,3,7,3,7,3,3,13,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n983 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n985 (hp : ∀ e ∈ ([(139,1),(61,1),(257,1),(277,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,190263787074979,1125899906842624,570791361224937,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(257,1),(277,1),(383,1),(823,1)] [] [3,3,13,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n986 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(257,1),(277,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,23811871286419,140737488355328,71435613859257,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(257,1),(277,1),(383,1)] [487,823] [7,3,3,7,3,13,3,0,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n984 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n985 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n987 (hp : ∀ e ∈ ([(139,1),(257,1),(277,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,2973321134809,17592186044416,8919963404427,false⟩ := by
  apply witness_split_prime _ [(139,1),(257,1),(277,1),(487,1),(617,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n988 (hp : ∀ e ∈ ([(3,1),(139,1),(257,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,11898103536213,70368744177664,35694310608639,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(257,1),(277,1),(487,1),(823,1)] [] [3,7,3,13,11,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n989 (hp : ∀ e ∈ ([(3,1),(139,1),(103,1),(257,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,1489070065893,8796093022208,4467210197679,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(103,1),(257,1),(277,1),(487,1)] [617,823] [7,3,7,7,3,13,0,3,13,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n987 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n988 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n990 (hp : ∀ e ∈ ([(139,1),(61,1),(257,1),(277,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,372428314627,2199023255552,1117284943881,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(257,1),(277,1),(617,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n991 (hp : ∀ e ∈ ([(3,1),(139,1),(61,1),(257,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,1490316870039,8796093022208,4470950610117,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(61,1),(257,1),(277,1),(823,1)] [] [3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n992 (hp : ∀ e ∈ ([(3,1),(139,1),(61,1),(103,1),(257,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,186515963079,1099511627776,559547889237,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(61,1),(103,1),(257,1),(277,1)] [383,487,617,823] [7,7,3,3,0,0,3,0,13,0,5,17,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n986 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n989 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n990 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n991 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n993 (hp : ∀ e ∈ ([(139,2),(257,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,762237470466151,4503599627370496,2286712411398453,false⟩ := by
  apply witness_split_prime _ [(139,2),(257,1),(383,1),(487,1),(823,1)] [] [3,7,13] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n994 (hp : ∀ e ∈ ([(139,2),(103,1),(257,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,95395454991511,562949953421312,286186364974533,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(257,1),(383,1),(487,1)] [823] [7,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n993 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n995 (hp : ∀ e ∈ ([(139,2),(61,1),(257,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,95475329976253,562949953421312,286425989928759,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(257,1),(383,1),(823,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n996 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(257,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,11948917360333,70368744177664,35846752080999,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(257,1),(383,1)] [487,823] [7,3,3,3,0,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n994 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n995 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n997 (hp : ∀ e ∈ ([(139,2),(257,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,1492027573063,8796093022208,4476082719189,false⟩ := by
  apply witness_split_prime _ [(139,2),(257,1),(487,1),(617,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n998 (hp : ∀ e ∈ ([(3,1),(139,2),(257,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,5970528489291,35184372088832,17911585467873,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(257,1),(487,1),(823,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n999 (hp : ∀ e ∈ ([(3,1),(139,2),(103,1),(257,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,747222885051,4398046511104,2241668655153,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(103,1),(257,1),(487,1)] [617,823] [7,3,0,3,13,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n997 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n998 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1000 (hp : ∀ e ∈ ([(139,2),(61,1),(257,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,186886410589,1099511627776,560659231767,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(257,1),(617,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1001 (hp : ∀ e ∈ ([(3,1),(139,2),(61,1),(103,1),(257,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨257,93594652953,549755813888,280783958859,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(61,1),(103,1),(257,1)] [277,383,487,617] [7,3,3,0,0,3,0,0,5,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n992 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n996 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n999 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1000 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1002 (hp : ∀ e ∈ ([(139,1),(43,1),(277,1),(383,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,190535508829453,1125899906842624,571606526488359,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(277,1),(383,1),(487,1),(617,1)] [] [3,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1003 (hp : ∀ e ∈ ([(139,1),(277,1),(383,1),(487,1),(823,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,6093696287490319,36028797018963968,18281088862470957,false⟩ := by
  apply witness_split_prime _ [(139,1),(277,1),(383,1),(487,1),(823,1),(1031,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1004 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(277,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,762450844894521,4503599627370496,2287352534683563,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(277,1),(383,1),(487,1),(823,1)] [1031] [3,7,3,11,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1003 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1005 (hp : ∀ e ∈ ([(139,1),(103,1),(277,1),(383,1),(487,1),(1031,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1031,762637566964159,4503599627370496,2287912700892477,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(277,1),(383,1),(487,1),(1031,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1006 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(103,1),(277,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,95422159203081,562949953421312,286266477609243,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(103,1),(277,1),(383,1),(487,1)] [617,823,1031] [7,3,7,3,7,0,3,3,13,0,5,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1002 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1004 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1005 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1007 (hp : ∀ e ∈ ([(139,1),(43,1),(61,1),(277,1),(383,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,23865844021759,140737488355328,71597532065277,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(61,1),(277,1),(383,1),(617,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1008 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(277,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,95502056547363,562949953421312,286506169642089,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(277,1),(383,1),(823,1)] [] [3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1009 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(103,1),(277,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,11952262241043,70368744177664,35856786723129,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(103,1),(277,1),(383,1)] [487,617,823] [7,3,7,3,0,0,3,3,13,0,17,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1006 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1007 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1008 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1010 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(277,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,1492445238873,8796093022208,4477335716619,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(277,1),(487,1),(617,1)] [] [3,13,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1011 (hp : ∀ e ∈ ([(139,1),(103,1),(277,1),(487,1),(773,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨773,1492932763859,8796093022208,4478798291577,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(277,1),(487,1),(773,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1012 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,5972199829461,35184372088832,17916599488383,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(277,1),(487,1),(823,1)] [] [7,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1013 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(103,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,747432056421,4398046511104,2242296169263,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(103,1),(277,1),(487,1)] [617,773,823] [7,7,0,3,3,13,0,5,7,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1010 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 773 1 387 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1011 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1012 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1014 (hp : ∀ e ∈ ([(3,1),(139,1),(43,1),(61,1),(277,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,186938726019,1099511627776,560816178057,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(43,1),(61,1),(277,1),(617,1)] [] [3,13,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1015 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(277,1),(773,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨773,186999791777,1099511627776,560999375331,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(277,1),(773,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1016 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(61,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,748057884183,4398046511104,2244173652549,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(61,1),(277,1),(823,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1017 (hp : ∀ e ∈ ([(3,2),(139,1),(43,1),(61,1),(103,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,93620853063,549755813888,280862559189,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,1),(43,1),(61,1),(103,1),(277,1)] [383,487,617,773,823] [7,7,3,0,0,7,3,3,0,13,0,5,17,5,7,7,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1009 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1013 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1014 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 773 1 387 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1015 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1016 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1018 (hp : ∀ e ∈ ([(139,2),(43,1),(383,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,95611681325971,562949953421312,286835043977913,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(383,1),(487,1),(617,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1019 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,382601687510247,2251799813685248,1147805062530741,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(383,1),(487,1),(823,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1020 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(103,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,47883321766167,281474976710656,143649965298501,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(103,1),(383,1),(487,1)] [617,823] [7,3,0,3,3,13,0,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1018 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1019 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1021 (hp : ∀ e ∈ ([(139,2),(43,1),(61,1),(383,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,11976001151713,70368744177664,35928003455139,false⟩ := by
  apply witness_split_prime _ [(139,2),(43,1),(61,1),(383,1),(617,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1022 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(103,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,5997705601101,35184372088832,17993116803303,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(103,1),(383,1)] [487,617] [7,3,3,0,3,3,13,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1020 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1021 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1023 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,748916563911,4398046511104,2246749691733,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(487,1),(617,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1024 (hp : ∀ e ∈ ([(139,2),(103,1),(487,1),(773,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨773,749161206413,4398046511104,2247483619239,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(487,1),(773,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1025 (hp : ∀ e ∈ ([(3,2),(139,2),(43,1),(103,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,375065183547,2199023255552,1125195550641,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,2),(43,1),(103,1),(487,1)] [617,773] [7,3,3,13,0,5,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1023 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 773 1 387 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1024 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n1026 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,93806797533,549755813888,281420392599,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(617,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n1027 (hp : ∀ e ∈ ([(3,2),(139,2),(43,1),(61,1),(103,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨103,46979417241,274877906944,140938251723,false⟩ := by
  apply witness_split_prime _ [(3,2),(139,2),(43,1),(61,1),(103,1)] [127,191,257,277,383,487,617] [0,3,7,5,3,11,3,0,3,7,3,0,3,0,0,0,5,0,5,11,7,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 127 7 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n947 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 191 6 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n982 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 257 1 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1001 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1017 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1022 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1025 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n1026 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
