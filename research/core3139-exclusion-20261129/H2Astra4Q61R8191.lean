import H2Astra4Q61R8191B000
import H2Astra4Root61
namespace Core3139HeightTwoLeaves.Astra4Q61R8191
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
private theorem eq_literal : take Astra4Root61.root.state 8191 = p9.state := by
  rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
  rfl
private theorem primes : ∀ t∈p9.stock, t.1.Prime := by
  intro t ht
  change t∈[(3,1),(139,2),(11,1),(13,1),(61,1),(8191,1)] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
theorem closed : Empty (take Astra4Root61.base 8191) := by
  have eq := congrArg (fun s => take s 8191) Astra4Root61.base_eq
  exact (eq.trans eq_literal).symm ▸ (@h9 primes)
#print axioms closed
end Core3139HeightTwoLeaves.Astra4Q61R8191
