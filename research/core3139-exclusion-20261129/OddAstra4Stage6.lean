import OddAstra3Frontier9
import OddAstra4Row17x61x2287
import OddAstra4Row17x61x3613
import OddAstra4Row17x103x277

namespace Core3139OddNext.Astra4
open Core3139Prefix Core3139LowFrontier Core3139LeafOdd

def remaining6 : Case → Finset ℕ
  | .a61 => {4447}
  | .a67 => {991}
  | .a103 => {271}
  | .a127 => {271}
  | .b47 => {61,103}
  | .b61 => ∅
theorem six_of_6 {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T<2)
    (M : Model false row.forbidden T row.state R) :
    ∃ c : Case, ∃ q∈remaining6 c, Prefix R (c.prefix ++ [q]) := by
  obtain ⟨c,q,mem,path⟩ := Astra3.six_of_9 lo hi M
  refine ⟨c,q,?_,path⟩
  cases c
  · simp only [Astra3.remaining9,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact (cut_17_61_2287 lo hi (advance M path)).elim
    · exact (cut_17_61_3613 lo hi (advance M path)).elim
    · decide
  · exact mem
  · simp only [Astra3.remaining9,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · decide
    · exact (cut_17_103_277 lo hi (advance M path)).elim
  · exact mem
  · exact mem
  · exact mem
theorem count_6 : (remaining6 .a61).card + (remaining6 .a67).card + (remaining6 .a103).card + (remaining6 .a127).card + (remaining6 .b47).card + (remaining6 .b61).card = 6 := by decide +kernel
#print axioms six_of_6
#print axioms count_6
end Core3139OddNext.Astra4
