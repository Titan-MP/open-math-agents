import OddAstra2Q43x61x103B002
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n210 (hp : ∀ e ∈ ([(139,2),(127,1),(191,1),(257,1),(487,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,48275703188243929,288230376151711744,144827109564731787,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(191,1),(257,1),(487,1),(823,1)] [] [3,23,5,3,7,3,13,3,3,5,5,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n211 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(191,1),(257,1),(487,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨487,6041795174227369,36028797018963968,18125385522682107,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(191,1),(257,1),(487,1)] [823] [7,3,23,7,3,3,13,3,7,3,3,5,3,0,3,3,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n210 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n212 (hp : ∀ e ∈ ([(139,2),(127,1),(191,1),(257,1),(823,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,193400199014915617,1152921504606846976,580200597044746851,false⟩ := by
  apply witness_split_prime _ [(139,2),(127,1),(191,1),(257,1),(823,1),(1951,1)] [] [23,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n213 (hp : ∀ e ∈ ([(139,2),(61,1),(127,1),(191,1),(257,1),(823,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨823,6046853992777987,36028797018963968,18140561978333961,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(127,1),(191,1),(257,1),(823,1)] [1951] [3,23,5,13,3,3,5,3,3,0,11,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n212 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n214 (hp : ∀ e ∈ ([(139,2),(103,1),(127,1),(191,1),(257,1),(1951,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1951,24204399147674737,144115188075855872,72613197443024211,false⟩ := by
  apply witness_split_prime _ [(139,2),(103,1),(127,1),(191,1),(257,1),(1951,1)] [] [23,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n215 (hp : ∀ e ∈ ([(139,2),(61,1),(103,1),(127,1),(191,1),(257,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨257,756775165560307,4503599627370496,2270325496680921,false⟩ := by
  apply witness_split_prime _ [(139,2),(61,1),(103,1),(127,1),(191,1),(257,1)] [277,487,823,1951] [7,3,23,3,13,3,3,7,3,3,5,3,3,0,3,0,3,0,0,3,11] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 277 1 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n209 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 487 3 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n211 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 823 3 103 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n213 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1951 5 61 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n214 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n216 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,54111068868083792466889187955761,324518553658426726783156020576256,162333206604251377400667563867283,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(15583,1),(16381,1),(24481,1)] [] [7,181,5,3,3,7,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n217 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,27056639598636236411388037652321,162259276829213363391578010288128,81169918795908709234164112956963,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1),(15583,1),(16381,1)] [24481] [3,7,181,5,0,5,3,5,3,3,7,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n216 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n218 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,27057186075238040662736666781371,162259276829213363391578010288128,81171558225714121988210000344113,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(15583,1),(24481,1)] [] [7,5,3,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n219 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,13529145653649313988503718723531,81129638414606681695789005144064,40587436960947941965511156170593,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(12241,1),(15583,1)] [16381,24481] [3,7,5,0,5,3,5,3,0,3,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n217 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n218 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n220 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,1691079415950510616144197813929,10141204801825835211973625643008,5073238247851531848432593441787,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(16381,1),(24481,1)] [] [7,181,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n221 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,845574246585115005605209159769,5070602400912917605986812821504,2536722739755345016815627479307,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1),(16381,1)] [24481] [3,7,181,0,5,3,5,3,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n220 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n222 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,845591325074820368526776405219,5070602400912917605986812821504,2536773975224461105580329215657,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(24481,1)] [] [7,3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n223 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,422812932896567792620247129459,2535301200456458802993406410752,1268438798689703377860741388377,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8191,1),(8863,1),(8893,1),(12241,1)] [15583,16381,24481] [3,7,0,5,5,0,3,3,3,5,0,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n219 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n221 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n222 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n224 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,13529424963912458383637462500601,81129638414606681695789005144064,40588274891737375150912387501803,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1),(15583,1),(16381,1)] [] [3,7,181,5,5,3,5,3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n225 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6765125442854950651387244694611,40564819207303340847894502572032,20295376328564851954161734083833,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381] [3,7,5,5,5,0,3,3,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n224 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n226 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,422821661902417200335714832689,2535301200456458802993406410752,1268464985707251601007144498067,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1),(16381,1)] [] [3,7,181,5,5,3,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n227 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,211423736807441504666982491579,1267650600228229401496703205376,634271210422324514000947474737,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8863,1),(8893,1)] [12241,15583,16381] [3,5,5,0,0,3,5,3,3,5,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n223 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n225 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n226 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n228 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,27058576774583225581947174051419,162259276829213363391578010288128,81175730323749676745841522154257,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(15583,1),(16381,1),(24481,1)] [] [7,181,5,3,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n229 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,13529841031725553055374182327659,81129638414606681695789005144064,40589523095176659166122546982977,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1),(15583,1),(16381,1)] [24481] [3,7,181,5,0,5,3,3,3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n228 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n230 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,13530114300751553674484421137609,81129638414606681695789005144064,40590342902254661023453263412827,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(15583,1),(24481,1)] [] [7,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n231 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,6765333489461205364542453296249,40564819207303340847894502572032,20296000468383616093627359888747,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(12241,1),(15583,1)] [16381,24481] [3,7,5,0,5,0,3,3,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n229 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n230 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n232 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,845634787218252638029151881091,5070602400912917605986812821504,2536904361654757914087455643273,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1),(16381,1),(24481,1)] [] [7,181,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n233 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,422834664855954844251249874451,2535301200456458802993406410752,1268503994567864532753749623353,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1),(16381,1)] [24481] [3,0,5,3,3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n232 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n234 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,422843205061028469452218000001,2535301200456458802993406410752,1268529615183085408356654000003,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(24481,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n235 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,211430238681101650037359606961,1267650600228229401496703205376,634290716043304950112078820883,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(8863,1),(12241,1)] [15583,16381,24481] [3,0,5,0,3,3,3,5,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n231 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n233 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n234 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n236 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6765473160296716792087686465779,40564819207303340847894502572032,20296419480890150376263059397337,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1),(15583,1),(16381,1)] [] [3,5,5,3,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n237 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3382943083816031209571469375569,20282409603651670423947251286016,10148829251448093628714408126707,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1),(8863,1),(15583,1)] [16381] [3,5,0,3,3,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n236 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n238 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,211434603674805947362298871131,1267650600228229401496703205376,634303811024417842086896613393,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1),(16381,1)] [] [3,5,3,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n239 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,105723755491138240329930410441,633825300114114700748351602688,317171266473414720989791231323,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1),(8863,1)] [8893,12241,15583,16381] [3,5,0,0,3,5,3,0,3,3,5,0,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n227 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n235 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n237 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n238 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n240 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,1691161692029697677234379449819,10141204801825835211973625643008,5073485076089093031703138349457,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(15583,1),(16381,1),(24481,1)] [] [7,181,5,3,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n241 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,845615386305115365672400590059,5070602400912917605986812821504,2536846158915346097017201770177,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(12241,1),(15583,1),(16381,1)] [24481] [3,7,181,5,0,5,3,3,5,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n240 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n242 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(8893,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,845632465625740411099859720009,5070602400912917605986812821504,2536897396877221233299579160027,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(8893,1),(15583,1),(24481,1)] [] [7,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n243 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,422833504012282520006265382649,2535301200456458802993406410752,1268500512036847560018796147947,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(8191,1),(8893,1),(12241,1),(15583,1)] [16381,24481] [3,7,5,0,5,0,3,3,5,3,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n241 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n242 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n244 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8893,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,52852194315501685735297618691,316912650057057350374175801344,158556582946505057205892856073,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8893,1),(16381,1),(24481,1)] [] [7,181,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n245 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8893,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,26427176611088441447889308051,158456325028528675187087900672,79281529833265324343667924153,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8893,1),(12241,1),(16381,1)] [24481] [3,0,5,3,5,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n244 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n246 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(8893,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,26427710374108681268409913601,158456325028528675187087900672,79283131122326043805229740803,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(8893,1),(24481,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n247 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,13214394946671474507030176561,79228162514264337593543950336,39643184840014423521090529683,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8191,1),(8893,1),(12241,1)] [15583,16381,24481] [3,0,5,0,3,3,5,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n243 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n245 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n246 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n248 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8893,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,422842233442824209891411160179,2535301200456458802993406410752,1268526700328472629674233480537,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8893,1),(15583,1),(16381,1)] [] [3,5,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n249 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8191,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,211434023205553574459468213969,1267650600228229401496703205376,634302069616660723378404641907,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8191,1),(8893,1),(15583,1)] [16381] [3,5,0,3,3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n248 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n250 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,13214667758881819304185152731,79228162514264337593543950336,39644003276645457912555458193,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8893,1),(16381,1)] [] [3,5,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n251 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,6607737232952871126340308041,39614081257132168796771975168,19823211698858613379020924123,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(8893,1)] [12241,15583,16381] [3,5,0,0,3,5,3,3,5,0,3,17,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n247 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n249 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n250 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n252 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(15583,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,845675929883736148730606703401,5070602400912917605986812821504,2537027789651208446191820110203,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(15583,1),(16381,1),(24481,1)] [] [5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n253 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,422855237028994493550563974361,2535301200456458802993406410752,1268565711086983480651691923083,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(12241,1),(15583,1),(16381,1)] [24481] [3,0,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n252 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n254 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(8191,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,422863777649574677629717325411,2535301200456458802993406410752,1268591332948724032889151976233,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(8191,1),(15583,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n255 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(8191,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,211440525395549349653419785971,1267650600228229401496703205376,634321576186648048960259357913,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(8191,1),(12241,1),(15583,1)] [16381,24481] [3,0,0,3,3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n253 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n254 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n256 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(16381,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,26429068719333857693114641889,158456325028528675187087900672,79287206158001573079343925667,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(16381,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n257 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,13215074147026908705584589329,79228162514264337593543950336,39645222441080726116753767987,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(12241,1),(16381,1)] [24481] [3,0,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n256 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n258 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,13215341058547318745149992779,79228162514264337593543950336,39646023175641956235449978337,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n259 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,6607940439429669080486134619,39614081257132168796771975168,19823821318289007241458403857,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(8191,1),(12241,1)] [15583,16381,24481] [3,0,0,3,3,3,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n255 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n257 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n258 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n260 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,211444890601623665960542609841,1267650600228229401496703205376,634334671804870997881627829523,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1),(15583,1),(16381,1)] [] [3,3,3,3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n261 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,105728899268536685665271016251,633825300114114700748351602688,317186697805610056995813048753,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1),(15583,1)] [16381] [3,0,3,3,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n260 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n262 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6608076860873434211819563049,39614081257132168796771975168,19824230582620302635458689147,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(16381,1)] [] [3,3,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n263 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,3304240129870844248154205539,19807040628566084398385987584,9912720389612532744462616617,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8191,1)] [8863,8893,12241,15583,16381] [3,0,0,5,3,0,3,3,0,0,3,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n239 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n251 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n259 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n261 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n262 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n264 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,3303282392288858584145606981,19807040628566084398385987584,9909847176866575752436820943,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(15583,1),(24481,1)] [] [5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n265 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1651708662391565619399794741,9903520314283042199192993792,4955125987174696858199384223,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1),(15583,1)] [24481] [3,0,5,5,3,5,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n264 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n266 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,103234199130120909354996509,618970019642690137449562112,309702597390362728064989527,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n267 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,51619208020579635285099149,309485009821345068724781056,154857624061738905855297447,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(8893,1),(12241,1)] [15583,24481] [3,0,5,5,3,3,5,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n265 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n266 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n268 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,825921797442919137026888621,4951760157141521099596496896,2477765392328757411080665863,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1),(15583,1)] [] [3,5,5,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n269 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,25811712465808998250150469,154742504910672534362390528,77435137397426994750451407,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1),(8893,1)] [12241,15583] [3,5,5,0,5,3,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n267 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n268 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n270 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,1651826919881767021668223799,9903520314283042199192993792,4955480759645301065004671397,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(15583,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n271 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,825947196857673710724264839,4951760157141521099596496896,2477841590573021132172794517,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1),(15583,1)] [24481] [3,0,5,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n270 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n272 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,25812506248455823469339471,154742504910672534362390528,77437518745367470408018413,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(8863,1),(12241,1)] [15583] [3,5,3,3,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n271 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n273 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,413007335345627055252285359,2475880078570760549798248448,1239022006036881165756856077,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1),(15583,1)] [] [3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n274 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,12907307470533297561949751,77371252455336267181195264,38721922411599892685849253,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(4447,1),(5503,1),(6121,1),(8863,1)] [8893,12241,15583] [3,5,0,5,0,3,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n269 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n272 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n273 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n275 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(15583,1),(24481,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨24481,103239221783144965339990199,618970019642690137449562112,309717665349434896019970597,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(15583,1),(24481,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n276 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,51621719449674340130175239,309485009821345068724781056,154865158349023020390525717,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(8893,1),(12241,1),(15583,1)] [24481] [3,0,5,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 24481 1 12241 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n275 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n277 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8893,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,1613282254507566171045071,9671406556917033397649408,4839846763522698513135213,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(8893,1),(12241,1)] [15583] [3,5,3,3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n276 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n278 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8893,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25812968282939027525267759,154742504910672534362390528,77438904848817082575803277,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8893,1),(15583,1)] [] [3,5,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n279 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,806707023922948495463351,4835703278458516698824704,2420121071768845486390053,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8893,1)] [12241,15583] [3,5,0,5,3,0,3,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n277 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n278 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
