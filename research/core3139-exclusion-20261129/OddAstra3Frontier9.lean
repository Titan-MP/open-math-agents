import OddAstra3Baseline
import OddAstra3Row17x61x1663
import OddAstra3Row17x61x1951
import OddAstra3Row17x61x2683
import OddAstra3Row17x67x571
import OddAstra3Row43x61x71

/-! Necessary six-prime prefixes for the low odd-with-31 row. -/
namespace Core3139OddNext.Astra3
open Core3139OddNext Core3139LeafOdd Core3139LowFrontier Core3139Prefix

def remaining9 : Case → Finset ℕ
  | .a61 => {2287,3613,4447}
  | .a67 => {991}
  | .a103 => {271,277}
  | .a127 => {271}
  | .b47 => {61,103}
  | .b61 => ∅

theorem six_of_9 {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T < 2)
    (M : Model false row.forbidden T row.state R) :
    ∃ c : Case, ∃ q ∈ remaining9 c, Prefix R (c.prefix ++ [q]) := by
  obtain ⟨c,q,hq,hp⟩ := Astra3Start.six_of_fourteen lo hi M
  refine ⟨c,q,?_,hp⟩
  cases c
  · simp only [Astra3Start.remainingFourteen,remainingFifteen,remainingSixth,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (cut_17_61_1663 lo hi (advance M hp)).elim
    · exact (cut_17_61_1951 lo hi (advance M hp)).elim
    · decide
    · exact (cut_17_61_2683 lo hi (advance M hp)).elim
    · decide
    · decide
  · simp only [Astra3Start.remainingFourteen,remainingFifteen,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (cut_17_67_571 lo hi (advance M hp)).elim
    · decide
  · simp only [Astra3Start.remainingFourteen,remainingFifteen,remainingSixth,sixthAfter2143,Case.sixth,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · decide
    · decide
  · simp only [Astra3Start.remainingFourteen,remainingFifteen,Finset.mem_singleton] at hq
    rcases hq with rfl
    · decide
  · simp only [Astra3Start.remainingFourteen,remainingFifteen,remainingSixth,sixthAfter2143,Case.sixth,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · decide
    · decide
  · simp only [Astra3Start.remainingFourteen,Finset.mem_singleton] at hq
    rcases hq with rfl
    · exact (cut_43_61_71 lo hi (advance M hp)).elim

theorem count_9 : (remaining9 .a61).card + (remaining9 .a67).card + (remaining9 .a103).card + (remaining9 .a127).card + (remaining9 .b47).card + (remaining9 .b61).card = 9 := by
  decide +kernel

#print axioms six_of_9
#print axioms count_9
end Core3139OddNext.Astra3
