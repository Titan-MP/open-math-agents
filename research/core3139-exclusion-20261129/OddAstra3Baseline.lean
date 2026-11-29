import OddAstra2Frontier15
import OddAstra2Q43x61x103

namespace Core3139OddNext.Astra3Start
open Core3139OddNext
open Core3139LeafOdd Core3139LowFrontier Core3139Prefix

def remainingFourteen : Case → Finset ℕ
  | .b61 => {71}
  | c => remainingFifteen c

/-- The complete odd-with-31 row has fourteen remaining six-prime
prefixes after the three new certified exclusions. -/
theorem six_of_fourteen {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T < 2)
    (M : Model false row.forbidden T row.state R) :
    ∃ c : Case, ∃ q ∈ remainingFourteen c, Prefix R (c.prefix ++ [q]) := by
  obtain ⟨c,q,hq,hp⟩ := six_of_fifteen lo hi M
  refine ⟨c,q,?_,hp⟩
  cases c <;> try exact hq
  simp only [remainingFifteen,remainingSixth,sixthAfter2143,Case.sixth,
    Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · decide
  · exact (excludes_43_61_103 lo hi (advance M hp)).elim

theorem count_fourteen :
    (remainingFourteen .a61).card + (remainingFourteen .a67).card +
    (remainingFourteen .a103).card + (remainingFourteen .a127).card +
    (remainingFourteen .b47).card + (remainingFourteen .b61).card = 14 := by
  decide +kernel

#print axioms six_of_fourteen
#print axioms count_fourteen
end Core3139OddNext.Astra3Start
