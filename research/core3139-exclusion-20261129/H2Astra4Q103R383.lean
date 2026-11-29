import H2Astra4Q103R383B000
import H2Astra4Root103
namespace Core3139HeightTwoLeaves.Astra4Q103R383
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
private theorem eq_literal : take Astra4Root103.root.state 383 = p5.state := by
  rw [take_by_shift _ 383 7 3 (by decide) (by decide)]
  rfl
private theorem primes : ∀ t∈p5.stock, t.1.Prime := by
  intro t ht
  change t∈[(139,2),(11,1),(31,1),(103,1),(383,1)] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num1
theorem closed : Empty (take Astra4Root103.base 383) := by
  have eq := congrArg (fun s => take s 383) Astra4Root103.base_eq
  exact (eq.trans eq_literal).symm ▸ (@h5 primes)
#print axioms closed
end Core3139HeightTwoLeaves.Astra4Q103R383
