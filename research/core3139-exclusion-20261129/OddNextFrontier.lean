import OddNextQ17x67x2143
import LeafOddRows

namespace Core3139OddNext
open Core3139LeafOdd Core3139LowFrontier Core3139Prefix

/-- The remaining sixth primes after discarding the certified 2143 branch. -/
def sixthAfter2143 (c : Case) : Finset ℕ :=
  match c with
  | .a67 => {571,991,1663}
  | other => other.sixth

theorem six_after_2143 {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T<2)
    (M : Model false row.forbidden T row.state R) :
    ∃ c : Case, ∃ q∈sixthAfter2143 c, Prefix R (c.prefix ++ [q]) := by
  obtain ⟨c,q,hq,hp⟩ := six lo hi M
  refine ⟨c,q,?_,hp⟩
  cases c <;> try exact hq
  simp only [Case.sixth, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact (excludes_17_67_2143 lo hi (advance M hp)).elim

#print axioms six_after_2143
end Core3139OddNext
