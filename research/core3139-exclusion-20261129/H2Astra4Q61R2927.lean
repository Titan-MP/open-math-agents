import H2Astra4Q61R2927B007
import H2Astra4Root61
namespace Core3139HeightTwoLeaves.Astra4Q61R2927
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
private theorem eq_literal : take Astra4Root61.root.state 2927 = p356.state := by
  rw [take_by_shift _ 2927 4 183 (by decide) (by decide)]
  rfl
private theorem primes : ∀ t∈p356.stock, t.1.Prime := by
  intro t ht
  change t∈[(139,2),(11,1),(13,1),(2927,1)] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num1
theorem closed : Empty (take Astra4Root61.base 2927) := by
  have eq := congrArg (fun s => take s 2927) Astra4Root61.base_eq
  exact (eq.trans eq_literal).symm ▸ (@h356 primes)
#print axioms closed
end Core3139HeightTwoLeaves.Astra4Q61R2927
