import H2Astra3Frontier3
import H2Astra4Root61
import H2Astra4Root103
import H2Astra4Root127
import H2Astra4Q61R6863
import H2Astra4Q61R8191
import H2Astra4Q103R383
import H2Astra4Q61R6343
import H2Astra4Q61R1667
import H2Astra4Q61R2111
import H2Astra4Q61R6143
import H2Astra4Q61R2927

namespace Core3139HeightTwoLeaves.Astra4Thirteen
open Core3139Prefix Core3139LowFrontier Core3139LowSeed NextFour
set_option Elab.async false

def next61 : List ℕ := [1663,1951,2287,2683,3613,4447]
private theorem group61 : Empty Astra4Root61.base ↔ ∀ r∈next61, Empty (take Astra4Root61.base r) := by
  refine Astra4Root61.root_iff.trans ?_
  constructor
  · intro h r hr
    have sub : ∀ n∈next61, n∈Astra4Root61.keep := by decide
    exact @h r (sub r hr)
  · intro h r hr
    simp only [Astra4Root61.keep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact @h 1663 (by decide)
    · exact @Astra4Q61R1667.closed
    · exact @h 1951 (by decide)
    · exact @Astra4Q61R2111.closed
    · exact @h 2287 (by decide)
    · exact @h 2683 (by decide)
    · exact @Astra4Q61R2927.closed
    · exact @h 3613 (by decide)
    · exact @h 4447 (by decide)
    · exact @Astra4Q61R6143.closed
    · exact @Astra4Q61R6343.closed
    · exact @Astra4Q61R6863.closed
    · exact @Astra4Q61R8191.closed

def next103 : List ℕ := [191,263,277]
private theorem group103 : Empty Astra4Root103.base ↔ ∀ r∈next103, Empty (take Astra4Root103.base r) := by
  refine Astra4Root103.root_iff.trans ?_
  constructor
  · intro h r hr
    have sub : ∀ n∈next103, n∈Astra4Root103.keep := by decide
    exact @h r (sub r hr)
  · intro h r hr
    simp only [Astra4Root103.keep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact @h 191 (by decide)
    · exact @h 263 (by decide)
    · exact @h 277 (by decide)
    · exact @Astra4Q103R383.closed

def next127 : List ℕ := [131,191,263,277]
private theorem group127 : Empty Astra4Root127.base ↔ ∀ r∈next127, Empty (take Astra4Root127.base r) := by
  refine Astra4Root127.root_iff.trans ?_
  constructor
  · intro h r hr
    have sub : ∀ n∈next127, n∈Astra4Root127.keep := by decide
    exact @h r (sub r hr)
  · intro h r hr
    simp only [Astra4Root127.keep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact @h 131 (by decide)
    · exact @h 191 (by decide)
    · exact @h 263 (by decide)
    · exact @h 277 (by decide)

def remainingPaths : List (List ℕ) :=
  (next61.map fun r => [7,11,13,31,61,r]) ++ ((next103.map fun r => [7,11,13,31,103,r]) ++ (next127.map fun r => [7,11,13,31,127,r]))

theorem row_iff_remaining : Empty Row.height2.state ↔
    ∀ p∈remainingPaths, Empty (after Row.height2.state p) := by
  refine Astra3Frontier3.row_iff_remaining.trans ?_
  simp only [remainingPaths,List.forall_mem_append,List.forall_mem_map]
  constructor
  · intro h
    exact ⟨group61.mp (@h [7,11,13,31,61] (by decide)),group103.mp (@h [7,11,13,31,103] (by decide)),group127.mp (@h [7,11,13,31,127] (by decide))⟩
  · rintro ⟨a,b,c⟩ p hp
    simp only [otherLeaves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact group61.mpr a
    · exact group103.mpr b
    · exact group127.mpr c

theorem remaining_count : remainingPaths.length = 13 := by decide

#print axioms row_iff_remaining
#print axioms remaining_count
end Core3139HeightTwoLeaves.Astra4Thirteen
