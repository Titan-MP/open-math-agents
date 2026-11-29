import OddNextQ17x61x4861B004
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x61x4861n120 (hp : ∀ e ∈ ([(139,2),(8191,1),(19441,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,96088412208059881,576460752303423488,288265236624179643,false⟩ := by
  apply witness_split_prime _ [(139,2),(8191,1),(19441,1),(31231,1)] [71167] [7,3,7,59,3,3,7,3,0,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n119 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n121 (hp : ∀ e ∈ ([(139,1),(61,1),(8191,1),(19441,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,96090138701486383,576460752303423488,288270416104459149,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(8191,1),(19441,1),(71167,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n122 (hp : ∀ e ∈ ([(139,2),(61,1),(8191,1),(19441,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨19441,187678689273211,1125899906842624,563036067819633,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(8191,1),(19441,1)] [31231,71167] [7,3,59,3,3,7,0,3,3,0,3,29,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n120 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n121 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n123 (hp : ∀ e ∈ ([(139,1),(8191,1),(9721,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,24599553162433360333,147573952589676412928,73798659487300080999,false⟩ := by
  apply witness_split_prime _ [(139,1),(8191,1),(9721,1),(31231,1),(71167,1)] [] [19] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n124 (hp : ∀ e ∈ ([(139,2),(8191,1),(9721,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,48046677386685361,288230376151711744,144140032160056083,false⟩ := by
  apply witness_split_prime _ [(139,2),(8191,1),(9721,1),(31231,1)] [71167] [7,3,7,3,19,3,7,3,0,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n123 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n125 (hp : ∀ e ∈ ([(139,2),(61,1),(8191,1),(9721,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9721,93844171515091,562949953421312,281532514545273,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(8191,1),(9721,1)] [16381,17791,19441,31231] [3,7,3,0,3,0,3,7,3,0,3,0,3,31,3,29,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n90 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n118 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 19441 1 9721 (by decide) (by decide)]
    exact OddNextQ17x61x4861n122 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n124 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n126 (hp : ∀ e ∈ ([(4861,1),(16381,1),(17791,1),(31231,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,3148697506352028973687,18889465931478580854784,9446092519056086921061,false⟩ := by
  apply witness_split_prime _ [(4861,1),(16381,1),(17791,1),(31231,1),(71167,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n127 (hp : ∀ e ∈ ([(139,1),(4861,1),(16381,1),(17791,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,6149886230738010979,36893488147419103232,18449658692214032937,false⟩ := by
  apply witness_split_prime _ [(139,1),(4861,1),(16381,1),(17791,1),(31231,1)] [71167] [7,3,7,7,3,181,3,37,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n126 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n128 (hp : ∀ e ∈ ([(61,1),(4861,1),(16381,1),(17791,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,6149996730411250597,36893488147419103232,18449990191233751791,false⟩ := by
  apply witness_split_prime _ [(61,1),(4861,1),(16381,1),(17791,1),(71167,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n129 (hp : ∀ e ∈ ([(139,1),(61,1),(4861,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,12011881146137449,72057594037927936,36035643438412347,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(4861,1),(16381,1),(17791,1)] [31231,71167] [7,3,7,3,181,3,3,37,0,3,3,0,3,29] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n127 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n128 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n130 (hp : ∀ e ∈ ([(139,2),(4861,1),(16381,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,48048686755808191,288230376151711744,144146060267424573,false⟩ := by
  apply witness_split_prime _ [(139,2),(4861,1),(16381,1),(31231,1)] [] [7,7,181,37,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n131 (hp : ∀ e ∈ ([(139,2),(61,1),(4861,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,93848096189821,562949953421312,281544288569463,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(4861,1),(16381,1)] [17791,31231] [3,7,181,3,37,0,0,3,31,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n129 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n130 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n132 (hp : ∀ e ∈ ([(139,1),(4861,1),(8191,1),(17791,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,3075130829373972769,18446744073709551616,9225392488121918307,false⟩ := by
  apply witness_split_prime _ [(139,1),(4861,1),(8191,1),(17791,1),(31231,1)] [] [7,7,7,3,37,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n133 (hp : ∀ e ∈ ([(139,1),(61,1),(4861,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6006307213723939,36028797018963968,18018921641171817,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(4861,1),(8191,1),(17791,1)] [31231] [7,7,3,3,37,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n132 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n134 (hp : ∀ e ∈ ([(139,2),(4861,1),(8191,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,24025809975998101,144115188075855872,72077429927994303,false⟩ := by
  apply witness_split_prime _ [(139,2),(4861,1),(8191,1),(31231,1)] [] [7,3,37,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n135 (hp : ∀ e ∈ ([(139,2),(61,1),(4861,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,46926912636031,281474976710656,140780737908093,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(4861,1),(8191,1)] [9721,16381,17791,31231] [3,7,0,3,0,3,37,3,0,3,0,3,31,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 9721 1 4861 (by decide) (by decide)]
    exact OddNextQ17x61x4861n125 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddNextQ17x61x4861n131 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n133 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n134 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n136 (hp : ∀ e ∈ ([(139,1),(17791,1),(19441,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,1501480341727579,9007199254740992,4504441025182737,false⟩ := by
  apply witness_split_prime _ [(139,1),(17791,1),(19441,1),(31231,1)] [] [7,7,59,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n137 (hp : ∀ e ∈ ([(139,1),(61,1),(17791,1),(19441,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨19441,2932672692049,17592186044416,8798018076147,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(17791,1),(19441,1)] [31231] [7,59,7,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n136 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n138 (hp : ∀ e ∈ ([(139,1),(9721,1),(17791,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,750778787198899,4503599627370496,2252336361596697,false⟩ := by
  apply witness_split_prime _ [(139,1),(9721,1),(17791,1),(31231,1)] [] [7,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n139 (hp : ∀ e ∈ ([(139,1),(61,1),(9721,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1466411770969,8796093022208,4399235312907,false⟩ := by
  apply witness_split_prime _ [(139,1),(61,1),(9721,1),(17791,1)] [19441,31231] [7,7,0,3,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 19441 1 9721 (by decide) (by decide)]
    exact OddNextQ17x61x4861n137 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n138 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n140 (hp : ∀ e ∈ ([(139,2),(19441,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,11730974509591,70368744177664,35192923528773,false⟩ := by
  apply witness_split_prime _ [(139,2),(19441,1),(31231,1)] [] [7,59,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n141 (hp : ∀ e ∈ ([(139,2),(61,1),(19441,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨19441,22912793221,137438953472,68738379663,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(19441,1)] [31231] [7,59,0,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n140 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n142 (hp : ∀ e ∈ ([(139,2),(9721,1),(31231,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨31231,5865788961871,35184372088832,17597366885613,false⟩ := by
  apply witness_split_prime _ [(139,2),(9721,1),(31231,1)] [] [7,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n143 (hp : ∀ e ∈ ([(139,2),(61,1),(9721,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9721,11456985901,68719476736,34370957703,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(9721,1)] [17791,19441,31231] [3,7,0,3,0,0,3,31,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddNextQ17x61x4861n139 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 19441 1 9721 (by decide) (by decide)]
    exact OddNextQ17x61x4861n141 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 31231 9 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n142 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
