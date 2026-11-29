import H2Astra4Q61R2111B004
import H2Astra4Root61
namespace Core3139HeightTwoLeaves.Astra4Q61R2111
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
private theorem eq_literal : take Astra4Root61.root.state 2111 = p199.state := by
  rw [take_by_shift _ 2111 6 33 (by decide) (by decide)]
  rfl
private theorem primes : ∀ t∈p199.stock, t.1.Prime := by
  intro t ht
  change t∈[(139,2),(13,1),(61,1),(2111,1)] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num1
theorem closed : Empty (take Astra4Root61.base 2111) := by
  have eq := congrArg (fun s => take s 2111) Astra4Root61.base_eq
  exact (eq.trans eq_literal).symm ▸ (@h199 primes)
#print axioms closed
end Core3139HeightTwoLeaves.Astra4Q61R2111
