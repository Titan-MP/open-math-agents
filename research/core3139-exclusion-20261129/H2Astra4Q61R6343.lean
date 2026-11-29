import H2Astra4Q61R6343B000
import H2Astra4Root61
namespace Core3139HeightTwoLeaves.Astra4Q61R6343
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
private theorem eq_literal : take Astra4Root61.root.state 6343 = p21.state := by
  rw [take_by_shift _ 6343 3 793 (by decide) (by decide)]
  rfl
private theorem primes : ∀ t∈p21.stock, t.1.Prime := by
  intro t ht
  change t∈[(3,1),(139,2),(11,1),(6343,1)] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num1
theorem closed : Empty (take Astra4Root61.base 6343) := by
  have eq := congrArg (fun s => take s 6343) Astra4Root61.base_eq
  exact (eq.trans eq_literal).symm ▸ (@h21 primes)
#print axioms closed
end Core3139HeightTwoLeaves.Astra4Q61R6343
