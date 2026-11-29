import OddAstra2Q43x61x103B009
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n700 (hp : ∀ e ∈ ([(3,1),(139,2),(43,1),(61,1),(103,1),(127,1),(191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨191,379859908004979,2251799813685248,1139579724014937,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(43,1),(61,1),(103,1),(127,1),(191,1)] [257,277,383,487,617,761,823,1031,1523,1667] [3,7,3,3,7,3,11,3,5,5,3,0,3,3,0,3,7,3,5,0,3,11,0,13,5,5,0,0,0,5,5,17,7,0,5,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 257 1 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n215 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n664 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n677 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n689 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n690 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n692 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n696 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1031 3 129 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n697 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n698 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n699 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n701 (hp : ∀ e ∈ ([(127,1),(277,1),(487,1),(823,1),(4111,1),(4447,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,1577790265179833878003,9444732965739290427392,4733370795539501634009,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(487,1),(823,1),(4111,1),(4447,1),(6121,1)] [] [29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n702 (hp : ∀ e ∈ ([(127,1),(277,1),(487,1),(823,1),(3061,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,789024015963971818423,4722366482869645213696,2367072047891915455269,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(487,1),(823,1),(3061,1),(4111,1),(4447,1)] [6121] [0,29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n701 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n703 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(487,1),(823,1),(4111,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,49317033249380910511,295147905179352825856,147951099748142731533,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(487,1),(823,1),(4111,1),(6121,1)] [] [29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n704 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(487,1),(823,1),(3061,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,24662545135820122051,147573952589676412928,73987635407460366153,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(487,1),(823,1),(3061,1),(4111,1)] [4447,6121] [0,29,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n702 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n703 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n705 (hp : ∀ e ∈ ([(127,1),(257,1),(277,1),(487,1),(823,1),(4447,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,98635878898374436061,590295810358705651712,295907636695123308183,false⟩ := by
  apply witness_split_prime _ [(127,1),(257,1),(277,1),(487,1),(823,1),(4447,1),(6121,1)] [] [29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n706 (hp : ∀ e ∈ ([(127,1),(257,1),(277,1),(487,1),(823,1),(3061,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,49325996619494224601,295147905179352825856,147977989858482673803,false⟩ := by
  apply witness_split_prime _ [(127,1),(257,1),(277,1),(487,1),(823,1),(3061,1),(4447,1)] [6121] [0,29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n705 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n707 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(487,1),(823,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,1541784018464065037,9223372036854775808,4625352055392195111,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(487,1),(823,1),(3061,1)] [4111,4447] [3,3,5,3,0,17,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n704 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n706 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n708 (hp : ∀ e ∈ ([(127,1),(277,1),(487,1),(823,1),(1531,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,394640891356040788633,2361183241434822606848,1183922674068122365899,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(487,1),(823,1),(1531,1),(4111,1),(4447,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n709 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(487,1),(823,1),(1531,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,12335301079039727821,73786976294838206464,37005903237119183463,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(487,1),(823,1),(1531,1),(4111,1)] [4447] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n708 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n710 (hp : ∀ e ∈ ([(127,1),(257,1),(277,1),(487,1),(823,1),(1531,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,24671055480054118871,147573952589676412928,74013166440162356613,false⟩ := by
  apply witness_split_prime _ [(127,1),(257,1),(277,1),(487,1),(823,1),(1531,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n711 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(487,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,771143852423549027,4611686018427387904,2313431557270647081,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(487,1),(823,1),(1531,1)] [3061,4111,4447] [23,3,0,5,3,3,5,5,3,3,0,3,17,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n707 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n709 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n710 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n712 (hp : ∀ e ∈ ([(127,1),(277,1),(383,1),(487,1),(823,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,98724664526037636869,590295810358705651712,296173993578112910607,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(383,1),(487,1),(823,1),(4111,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n713 (hp : ∀ e ∈ ([(139,1),(127,1),(277,1),(383,1),(487,1),(823,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,3085839525324765353,18446744073709551616,9257518575974296059,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(277,1),(383,1),(487,1),(823,1),(4111,1)] [4447] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n712 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n714 (hp : ∀ e ∈ ([(127,1),(257,1),(277,1),(383,1),(487,1),(823,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,6171792455167033003,36893488147419103232,18515377365501099009,false⟩ := by
  apply witness_split_prime _ [(127,1),(257,1),(277,1),(383,1),(487,1),(823,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n715 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,192911884701645511,1152921504606846976,578735654104936533,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(383,1),(487,1),(823,1)] [1531,4111,4447] [3,23,3,5,3,7,3,5,0,3,3,5,3,13,3,0,5,3,17,11,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n711 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n713 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n714 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n716 (hp : ∀ e ∈ ([(103,1),(127,1),(277,1),(487,1),(3061,1),(4111,1),(4447,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4447,98747841609099753703,590295810358705651712,296243524827299261109,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(277,1),(487,1),(3061,1),(4111,1),(4447,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n717 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(277,1),(487,1),(3061,1),(4111,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4111,3086563972040671411,18446744073709551616,9259691916122014233,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(277,1),(487,1),(3061,1),(4111,1)] [4447] [3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4447 5 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n716 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n718 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(257,1),(277,1),(487,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,192957173635235357,1152921504606846976,578871520905706071,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(257,1),(277,1),(487,1),(3061,1)] [4111] [3,5,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4111 4 257 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n717 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n719 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(257,1),(277,1),(487,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,96510105467345747,576460752303423488,289530316402037241,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(257,1),(277,1),(487,1),(1531,1)] [3061] [23,0,3,5,5,3,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n718 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n720 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(257,1),(277,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,24143285691700471,144115188075855872,72429857075101413,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(257,1),(277,1),(383,1),(487,1)] [823,1531] [7,3,23,7,3,3,0,3,7,3,5,3,13,3,3,5,3,0,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n715 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n719 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n721 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(823,1),(1951,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,6176633716680474101,36893488147419103232,18529901150041422303,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(823,1),(1951,1),(3061,1)] [] [47,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n722 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(823,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,3089325782501733371,18446744073709551616,9267977347505200113,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(823,1),(1531,1),(1951,1)] [3061] [23,0,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n721 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n723 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(257,1),(277,1),(823,1),(3061,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨3061,193118737425683711,1152921504606846976,579356212277051133,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(257,1),(277,1),(823,1),(3061,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n724 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(257,1),(277,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,96590913753257681,576460752303423488,289772741259773043,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(257,1),(277,1),(823,1),(1531,1)] [1951,3061] [23,0,5,3,5,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n722 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 3061 1 1531 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n723 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n725 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(383,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,772835907706181503,4611686018427387904,2318507723118544509,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(383,1),(823,1),(1951,1)] [] [23,3,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n726 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(257,1),(277,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,24163500958522333,144115188075855872,72490502875566999,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(257,1),(277,1),(383,1),(823,1)] [1531,1951] [3,23,5,0,3,5,13,3,5,3,3,0,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n724 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n725 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n727 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(257,1),(277,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,386634939972877931,2305843009213693952,1159904819918633793,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(257,1),(277,1),(1531,1),(1951,1)] [] [23,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n728 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(257,1),(277,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,12088534771063841,72057594037927936,36265604313191523,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(257,1),(277,1),(1531,1)] [1951] [23,5,3,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n727 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n729 (hp : ∀ e ∈ ([(139,1),(103,1),(127,1),(257,1),(277,1),(383,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,96721869372705583,576460752303423488,290165608118116749,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(127,1),(257,1),(277,1),(383,1),(1951,1)] [] [23,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n730 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(127,1),(257,1),(277,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,3024107653375213,18014398509481984,9072322960125639,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(127,1),(257,1),(277,1),(383,1)] [487,823,1531,1951] [7,3,23,3,0,7,3,5,3,13,3,3,5,3,3,0,3,0,3,0,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n720 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n726 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n728 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n729 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n731 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(487,1),(2467,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2467,1509835123866893,9007199254740992,4529505371600679,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(487,1),(2467,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n732 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,377611784120743,2251799813685248,1132835352362229,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(487,1),(617,1)] [2467] [3,23,3,0,7,3,3,5,13,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2467 2 617 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n731 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n733 (hp : ∀ e ∈ ([(139,1),(257,1),(277,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,3018152263686031,18014398509481984,9054456791058093,false⟩ := by
  apply witness_split_prime _ [(139,1),(257,1),(277,1),(487,1),(761,1),(823,1)] [] [3,23,5,3,17,7,3,3,5,13,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n734 (hp : ∀ e ∈ ([(139,1),(103,1),(257,1),(277,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,377727440048191,2251799813685248,1133182320144573,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(257,1),(277,1),(487,1),(761,1)] [823] [3,23,3,7,3,3,5,13,3,0,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n733 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n735 (hp : ∀ e ∈ ([(139,1),(257,1),(277,1),(487,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,6040270561884133,36028797018963968,18120811685652399,false⟩ := by
  apply witness_split_prime _ [(139,1),(257,1),(277,1),(487,1),(823,1),(1523,1)] [] [23,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n736 (hp : ∀ e ∈ ([(127,1),(257,1),(277,1),(487,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,6040612953352801,36028797018963968,18121838860058403,false⟩ := by
  apply witness_split_prime _ [(127,1),(257,1),(277,1),(487,1),(823,1),(1667,1)] [] [23,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n737 (hp : ∀ e ∈ ([(3,1),(139,1),(127,1),(257,1),(277,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,1511059149099051,9007199254740992,4533177447297153,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(127,1),(257,1),(277,1),(487,1),(823,1)] [1523,1667] [3,23,5,7,3,3,5,13,3,5,3,11,3,5,11,23,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n735 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n736 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n738 (hp : ∀ e ∈ ([(139,1),(103,1),(257,1),(277,1),(487,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,755951236785013,4503599627370496,2267853710355039,false⟩ := by
  apply witness_split_prime _ [(139,1),(103,1),(257,1),(277,1),(487,1),(1523,1)] [] [23,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n739 (hp : ∀ e ∈ ([(103,1),(127,1),(257,1),(277,1),(487,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,755994087722161,4503599627370496,2267982263166483,false⟩ := by
  apply witness_split_prime _ [(103,1),(127,1),(257,1),(277,1),(487,1),(1667,1)] [] [23,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n740 (hp : ∀ e ∈ ([(3,1),(139,1),(103,1),(127,1),(257,1),(277,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,189111898368411,1125899906842624,567335695105233,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(103,1),(127,1),(257,1),(277,1),(487,1)] [617,761,823,1523,1667] [7,3,23,7,3,7,3,5,3,13,3,3,5,3,0,3,3,11,3,13,5,11,23,0,0,0,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n732 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n734 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n737 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n738 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n739 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n741 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(277,1),(617,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,1512773287103839,9007199254740992,4538319861311517,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(277,1),(617,1),(1951,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n742 (hp : ∀ e ∈ ([(139,1),(61,1),(127,1),(257,1),(277,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,47298395957629,281474976710656,141895187872887,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(127,1),(257,1),(277,1),(617,1)] [1951] [3,3,3,13,5,3,0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n741 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n743 (hp : ∀ e ∈ ([(139,1),(257,1),(277,1),(761,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,12091201368483463,72057594037927936,36273604105450389,false⟩ := by
  apply witness_split_prime _ [(139,1),(257,1),(277,1),(761,1),(823,1),(1951,1)] [] [23,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n744 (hp : ∀ e ∈ ([(139,1),(61,1),(257,1),(277,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,378043712699893,2251799813685248,1134131138099679,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(257,1),(277,1),(761,1),(823,1)] [1951] [3,23,5,3,3,13,3,3,0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n743 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n745 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(257,1),(277,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,47312882634373,281474976710656,141938647903119,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(257,1),(277,1),(761,1)] [823] [3,3,3,13,0,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n744 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n746 (hp : ∀ e ∈ ([(139,1),(257,1),(277,1),(823,1),(1523,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,24198291306439309,144115188075855872,72594873919317927,false⟩ := by
  apply witness_split_prime _ [(139,1),(257,1),(277,1),(823,1),(1523,1),(1951,1)] [] [23,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n747 (hp : ∀ e ∈ ([(139,1),(61,1),(257,1),(277,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,756584197689799,4503599627370496,2269752593069397,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(257,1),(277,1),(823,1),(1523,1)] [1951] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n746 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n748 (hp : ∀ e ∈ ([(127,1),(257,1),(277,1),(823,1),(1667,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,24199662981501673,144115188075855872,72598988944505019,false⟩ := by
  apply witness_split_prime _ [(127,1),(257,1),(277,1),(823,1),(1667,1),(1951,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n749 (hp : ∀ e ∈ ([(61,1),(127,1),(257,1),(277,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,756627084506203,4503599627370496,2269881253518609,false⟩ := by
  apply witness_split_prime _ [(61,1),(127,1),(257,1),(277,1),(823,1),(1667,1)] [1951] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n748 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n750 (hp : ∀ e ∈ ([(3,1),(139,1),(127,1),(257,1),(277,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,6053544968977923,36028797018963968,18160634906933769,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(127,1),(257,1),(277,1),(823,1),(1951,1)] [] [23,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n751 (hp : ∀ e ∈ ([(3,1),(139,1),(61,1),(127,1),(257,1),(277,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,189270242494953,1125899906842624,567810727484859,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(61,1),(127,1),(257,1),(277,1),(823,1)] [1523,1667,1951] [3,23,5,3,13,3,5,3,3,0,11,5,11,23,0,7,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n747 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n749 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n750 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n752 (hp : ∀ e ∈ ([(139,1),(61,1),(103,1),(257,1),(277,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,94687937256439,562949953421312,284063811769317,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(103,1),(257,1),(277,1),(1523,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n753 (hp : ∀ e ∈ ([(61,1),(103,1),(127,1),(257,1),(277,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,94693304622283,562949953421312,284079913866849,false⟩ := by
  apply witness_split_prime _ [(61,1),(103,1),(127,1),(257,1),(277,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n754 (hp : ∀ e ∈ ([(3,1),(139,1),(61,1),(103,1),(127,1),(257,1),(277,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨277,23687527311033,140737488355328,71062581933099,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,1),(61,1),(103,1),(127,1),(257,1),(277,1)] [383,487,617,761,823,1523,1667] [7,3,7,3,3,13,3,5,3,0,3,0,3,3,11,0,13,5,11,23,0,0,0,5,5,17,7,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 383 7 3 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n730 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n740 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 617 1 309 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n742 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 761 1 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n745 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n751 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n752 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n753 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n755 (hp : ∀ e ∈ ([(139,2),(127,1),(257,1),(487,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,386963882624091389,2305843009213693952,1160891647872274167,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(257,1),(487,1),(823,1),(1531,1)] [] [23,5,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n756 (hp : ∀ e ∈ ([(139,2),(127,1),(257,1),(383,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,96804158749201177,576460752303423488,290412476247603531,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(257,1),(383,1),(487,1),(823,1)] [1531] [3,23,5,7,3,0,13,3,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n755 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n757 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(257,1),(487,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,48429258700220429,288230376151711744,145287776100661287,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(257,1),(487,1),(1531,1)] [] [23,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n758 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(257,1),(383,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,12115222783921897,72057594037927936,36345668351765691,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(257,1),(383,1),(487,1)] [823,1531] [7,3,23,7,3,3,0,3,13,3,3,5,3,0,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n756 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n757 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n759 (hp : ∀ e ∈ ([(139,2),(127,1),(257,1),(823,1),(1531,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,1550239291580292197,9223372036854775808,4650717874740876591,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(257,1),(823,1),(1531,1),(1951,1)] [] [23,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n760 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(257,1),(823,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,48469808706508367,288230376151711744,145409426119525101,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(257,1),(823,1),(1531,1)] [1951] [5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n759 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n761 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(257,1),(383,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,12125366906984131,72057594037927936,36376100720952393,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(257,1),(383,1),(823,1)] [1531] [3,5,0,13,5,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n760 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n762 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(127,1),(257,1),(1531,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1531,6066087845407487,36028797018963968,18198263536222461,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(127,1),(257,1),(1531,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n763 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(127,1),(257,1),(383,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨383,1517512504762291,9007199254740992,4552537514286873,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(127,1),(257,1),(383,1)] [487,823,1531] [7,3,3,0,3,13,3,5,3,0,3,0,3,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n758 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n761 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1531 2 383 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n762 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n764 (hp : ∀ e ∈ ([(139,2),(127,1),(257,1),(487,1),(617,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨617,189487501779001,1125899906842624,568462505337003,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(257,1),(487,1),(617,1)] [] [3,3,7,13,5,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n765 (hp : ∀ e ∈ ([(139,2),(257,1),(487,1),(761,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,1514524060116817,9007199254740992,4543572180350451,false⟩ := by
  apply witness_split_prime _ [(139,2),(257,1),(487,1),(761,1),(823,1)] [] [3,5,3,7,13,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n766 (hp : ∀ e ∈ ([(139,2),(103,1),(257,1),(487,1),(761,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨761,189545538507937,1125899906842624,568636615523811,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(257,1),(487,1),(761,1)] [823] [3,3,7,13,0,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n765 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n767 (hp : ∀ e ∈ ([(139,2),(257,1),(487,1),(823,1),(1523,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1523,3031038296396731,18014398509481984,9093114889190193,false⟩ := by
  apply witness_split_prime _ [(139,2),(257,1),(487,1),(823,1),(1523,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n768 (hp : ∀ e ∈ ([(139,1),(127,1),(257,1),(487,1),(823,1),(1667,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1667,3031210110166207,18014398509481984,9093630330498621,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(257,1),(487,1),(823,1),(1667,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n769 (hp : ∀ e ∈ ([(3,1),(139,2),(127,1),(257,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,758257118139957,4503599627370496,2274771354419871,false⟩ := by
  apply witness_split_prime _ [(3,1),(139,2),(127,1),(257,1),(487,1),(823,1)] [1523,1667] [3,5,7,13,5,11,5,23,0,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1523 2 381 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n767 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1667 2 417 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n768 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
