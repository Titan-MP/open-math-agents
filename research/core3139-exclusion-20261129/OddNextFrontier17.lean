import OddNextFrontier
import OddNextQ17x61x4861

namespace Core3139OddNext
open Core3139LeafOdd Core3139LowFrontier Core3139Prefix

/-- The full low odd-with-31 row has seventeen remaining six-prime prefixes. -/
def remainingSixth (c : Case) : Finset ℕ :=
  match c with
  | .a61 => {1663,1951,2287,2683,3613,4447}
  | other => sixthAfter2143 other

theorem six_of_seventeen {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T<2)
    (M : Model false row.forbidden T row.state R) :
    ∃ c : Case, ∃ q∈remainingSixth c, Prefix R (c.prefix ++ [q]) := by
  obtain ⟨c,q,hq,hp⟩ := six_after_2143 lo hi M
  refine ⟨c,q,?_,hp⟩
  cases c <;> try exact hq
  simp only [sixthAfter2143, Case.sixth, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (excludes_17_61_4861 lo hi (advance M hp)).elim

theorem count_seventeen :
    (remainingSixth .a61).card + (remainingSixth .a67).card + (remainingSixth .a103).card +
    (remainingSixth .a127).card + (remainingSixth .b47).card + (remainingSixth .b61).card = 17 := by
  decide +kernel

#print axioms six_of_seventeen
#print axioms count_seventeen
end Core3139OddNext
