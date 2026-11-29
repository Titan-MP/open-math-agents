import OddNextFrontier17
import OddAstra2Q17x67x1663
import OddAstra2Q17x127x277

namespace Core3139OddNext
open Core3139LeafOdd Core3139LowFrontier Core3139Prefix

def remainingFifteen : Case → Finset ℕ
  | .a67 => {571,991}
  | .a127 => {271}
  | c => remainingSixth c

theorem six_of_fifteen {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T < 2)
    (M : Model false row.forbidden T row.state R) :
    ∃ c : Case, ∃ q ∈ remainingFifteen c, Prefix R (c.prefix ++ [q]) := by
  obtain ⟨c,q,hq,hp⟩ := six_of_seventeen lo hi M
  refine ⟨c,q,?_,hp⟩
  cases c <;> try exact hq
  · simp only [remainingSixth,sixthAfter2143,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · decide
    · exact (excludes_17_67_1663 lo hi (advance M hp)).elim
  · simp only [remainingSixth,sixthAfter2143,Case.sixth,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · decide
    · exact (excludes_17_127_277 lo hi (advance M hp)).elim

theorem count_fifteen :
    (remainingFifteen .a61).card + (remainingFifteen .a67).card + (remainingFifteen .a103).card +
    (remainingFifteen .a127).card + (remainingFifteen .b47).card + (remainingFifteen .b61).card = 15 := by
  decide +kernel

#print axioms six_of_fifteen
#print axioms count_fifteen
end Core3139OddNext
