import OddAstra2Q17x67x1663B005
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n210 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,1612161096100632730287107,9671406556917033397649408,4836483288301898190861321,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1),(71167,1)] [94291] [3,3,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n209 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n211 (hp : ∀ e ∈ ([(139,1),(1663,1),(7933,1),(8191,1),(8893,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,12595051965104194611673,75557863725914323419136,37785155895312583835019,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(7933,1),(8191,1),(8893,1),(94291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n212 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,3148796385375074817119,18889465931478580854784,9446389156125224451357,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8191,1),(8893,1)] [16381,17791,63463,71143,71167,94291] [3,7,3,5,3,0,0,3,7,5,3,0,7,3,5,53,3,5,7,3,5,3,3,0,3,7,3,0,3,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n160 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n194 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n204 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n208 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n210 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n211 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n213 (hp : ∀ e ∈ ([(1663,1),(4447,1),(16381,1),(17791,1),(63463,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,12897067961937069753457423,77371252455336267181195264,38691203885811209260372269,false⟩ := by
  apply witness_split_prime _ [(1663,1),(4447,1),(16381,1),(17791,1),(63463,1),(94291,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n214 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(17791,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,3224301185338394388629369,19342813113834066795298816,9672903556015183165888107,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(17791,1),(63463,1)] [94291] [3,3,3,3,5,3,3,3,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n213 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n215 (hp : ∀ e ∈ ([(1663,1),(4447,1),(7933,1),(16381,1),(17791,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,1612158897972783737834293,9671406556917033397649408,4836476693918351213502879,false⟩ := by
  apply witness_split_prime _ [(1663,1),(4447,1),(7933,1),(16381,1),(17791,1),(94291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n216 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,403043998917313752658979,2417851639229258349412352,1209131996751941257976937,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(16381,1),(17791,1)] [63463,94291] [7,3,7,3,181,3,3,0,5,3,3,5,3,5,3,5,3,3,3,0,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n214 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n215 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n217 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(63463,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,12897748437804368133077753,77371252455336267181195264,38693245313413104399233259,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(63463,1),(71167,1)] [] [3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n218 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,25191268886630139959501,151115727451828646838272,75573806659890419878503,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(4447,1),(16381,1),(63463,1)] [71167] [3,3,3,5,7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n217 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n219 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(16381,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,1612243958796496421532323,9671406556917033397649408,4836731876389489264596969,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(16381,1),(71167,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n220 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3148958228852038200191,18889465931478580854784,9446874686556114600573,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(16381,1)] [17791,63463,71167] [3,7,3,181,3,3,0,3,5,3,7,3,5,3,5,3,5,3,3,7,0,3,0,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n216 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n218 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n219 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n221 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(4447,1),(8191,1),(17791,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,1612249008553005826095059,9671406556917033397649408,4836747025659017478285177,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(4447,1),(8191,1),(17791,1),(63463,1)] [] [3,3,7,3,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n222 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201534301637977959100769,1208925819614629174706176,604602904913933877302307,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(8191,1),(17791,1)] [63463] [7,3,7,3,3,7,3,0,5,3,3,5,3,5,3,5,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n221 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n223 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,1574575230604178310101,9444732965739290427392,4723725691812534930303,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(8191,1)] [8893,16381,17791] [3,7,0,3,5,3,0,3,5,3,7,3,53,3,5,7,3,5,3,3,3,0,3,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n212 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n220 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n222 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n224 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(17791,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,393619273537289149031,2361183241434822606848,1180857820611867447093,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(17791,1),(63463,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n225 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,49203184484996215421,295147905179352825856,147609553454988646263,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(17791,1)] [63463] [7,3,7,3,3,0,3,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n224 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n226 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,384421485212437409,2305843009213693952,1153264455637312227,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(7933,1),(8893,1)] [17791] [3,7,5,3,5,3,7,3,53,3,5,7,3,5,3,3,3,0,3,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n225 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n227 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,24604358642165542559,147573952589676412928,73813075926496627677,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(4447,1),(7933,1),(17791,1)] [] [7,7,3,5,3,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n228 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(4447,1),(7933,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7933,192232356318420011,1152921504606846976,576697068955260033,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(4447,1),(7933,1)] [8191,8893,17791] [0,3,7,5,3,0,3,5,3,7,3,53,3,7,3,3,3,0,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n223 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n226 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n227 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n229 (hp : ∀ e ∈ ([(1663,1),(3967,1),(16381,1),(17791,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,12897265380055186381435183,77371252455336267181195264,38691796140165559144305549,false⟩ := by
  apply witness_split_prime _ [(1663,1),(3967,1),(16381,1),(17791,1),(71143,1),(94291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n230 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(17791,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,3224350540391351333314649,19342813113834066795298816,9673051621174053999943947,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(17791,1),(71143,1)] [94291] [3,3,3,0,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n229 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n231 (hp : ∀ e ∈ ([(1663,1),(3967,1),(8893,1),(16381,1),(17791,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,1612180833319241140942933,9671406556917033397649408,4836542499957723422828799,false⟩ := by
  apply witness_split_prime _ [(1663,1),(3967,1),(8893,1),(16381,1),(17791,1),(94291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n232 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,403049482812086746512899,2417851639229258349412352,1209148448436260239538697,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(16381,1),(17791,1)] [71143,94291] [7,3,7,3,181,3,3,0,5,3,3,5,3,5,3,5,3,3,3,0,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n230 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n231 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n233 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(71143,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,12897945866338671257265113,77371252455336267181195264,38693837599016013771795339,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(71143,1),(71167,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n234 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,25191654494654478968621,151115727451828646838272,75574963483963436905863,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(16381,1),(71143,1)] [71167] [7,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n233 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n235 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(16381,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,1612265895300307879775363,9671406556917033397649408,4836797685900923639326089,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(16381,1),(71167,1)] [] [7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n236 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3149001074188075867871,18889465931478580854784,9447003222564227603613,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(16381,1)] [17791,71143,71167] [3,7,3,181,3,5,3,0,5,3,7,3,5,3,5,3,5,3,3,7,0,3,0,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n232 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n234 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n235 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n237 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(17791,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,1612273687585956826273139,9671406556917033397649408,4836821062757870478819417,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(17791,1),(71143,1)] [] [3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n238 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201537043752750292453889,1208925819614629174706176,604611131258250877361667,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(8893,1),(17791,1)] [71143] [7,3,7,3,3,0,3,7,5,3,3,5,3,5,3,5,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n237 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n239 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,1574596654579972494581,9444732965739290427392,4723789963739917483743,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(8191,1),(8893,1)] [16381,17791] [3,7,5,3,0,3,3,5,7,3,53,3,5,7,3,5,3,3,3,0,3,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n236 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n238 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n240 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,201547402458714692650721,1208925819614629174706176,604642207376144077952163,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(16381,1),(17791,1)] [] [7,7,181,5,5,3,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n241 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1574677586519101921109,9444732965739290427392,4724032759557305763327,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(16381,1)] [17791] [3,7,181,3,5,5,7,3,3,3,5,3,3,0,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n240 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n242 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,100779853094397902905931,604462909807314587353088,302339559283193708717793,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(8191,1),(17791,1)] [] [7,7,3,5,5,3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n243 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,787386857406627424199,4722366482869645213696,2362160572219882272597,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(3967,1),(4447,1),(8191,1)] [8893,16381,17791] [3,7,0,3,0,3,5,3,5,3,7,3,53,3,7,3,3,3,0,3,3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n239 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n241 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n242 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n244 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,24604693413838394879,147573952589676412928,73814080241515184637,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(3967,1),(8893,1),(17791,1)] [] [7,7,3,5,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
