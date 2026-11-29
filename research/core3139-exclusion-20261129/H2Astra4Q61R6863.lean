import H2Astra4Q61R6863B000
import H2Astra4Root61
namespace Core3139HeightTwoLeaves.Astra4Q61R6863
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
private theorem eq_literal : take Astra4Root61.root.state 6863 = p9.state := by
  rw [take_by_shift _ 6863 4 429 (by decide) (by decide)]
  rfl
private theorem primes : ∀ t∈p9.stock, t.1.Prime := by
  intro t ht
  change t∈[(139,2),(61,1),(6863,1)] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num1
theorem closed : Empty (take Astra4Root61.base 6863) := by
  have eq := congrArg (fun s => take s 6863) Astra4Root61.base_eq
  exact (eq.trans eq_literal).symm ▸ (@h9 primes)
#print axioms closed
end Core3139HeightTwoLeaves.Astra4Q61R6863
