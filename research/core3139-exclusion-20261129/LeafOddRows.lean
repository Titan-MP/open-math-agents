import LeafOdd17_61
import LeafOdd17_67
import LeafOdd17_103
import LeafOdd17_127
import LeafOdd43_47
import LeafOdd43_61
import LeafOdd47_61
import PackingRowOdd

/-! Exact six-prime refinement of the low odd-with-31 row. The first
three primes are 7, 11 and 13. Each surviving fourth/fifth pair has
its own list of possible sixth primes. -/

namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

inductive Case where
  | a61 | a67 | a103 | a127 | b47 | b61

def Case.pair : Case → ℕ × ℕ
  | .a61 => (17,61) | .a67 => (17,67) | .a103 => (17,103)
  | .a127 => (17,127) | .b47 => (43,47) | .b61 => (43,61)

def Case.prefix (c : Case) := [7,11,13,c.pair.1,c.pair.2]
def Case.state (c : Case) := Core3139LeafOdd.state c.pair.1 c.pair.2

def Case.sixth : Case → Finset ℕ
  | .a61 => {1663,1951,2287,2683,3613,4447,4861}
  | .a67 => {571,991,1663,2143}
  | .a103 | .a127 => {271,277}
  | .b47 => {61,103}
  | .b61 => {71,103}

theorem Case.step (c : Case) : Next c.state c.sixth := by
  cases c
  · exact next17_61
  · exact next17_67
  · exact next17_103
  · exact next17_127
  · exact next43_47
  · exact next43_61

theorem five {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T<2)
    (M : Model false row.forbidden T row.state R) : ∃ c : Case, Prefix R c.prefix := by
  obtain ⟨path,hp,h⟩ := odd31_prefix lo hi M
  simp only [odd31Paths,oddTails,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.a61,h⟩
  · exact ⟨.a67,h⟩
  · exact ⟨.a103,h⟩
  · exact ⟨.a127,h⟩
  · exact ⟨.b47,h⟩
  · exact ⟨.b61,h⟩
  · exact (excluded47_61 lo hi (advance M h)).elim
  · exact (Core3139PackingRow.excludes_odd_61_103 lo hi (advance M h)).elim

theorem six {T : ℚ} {R : Finset ℕ} (lo : Interval T) (hi : T<2)
    (M : Model false row.forbidden T row.state R) :
    ∃ c : Case, ∃ q∈c.sixth, Prefix R (c.prefix ++ [q]) := by
  obtain ⟨c,h⟩ := five lo hi M
  obtain ⟨q,hq,hm,child⟩ := c.step lo hi (advance M h)
  refine ⟨c,q,hq,prefix_append h ⟨hm,?_,trivial⟩⟩
  intro r hr
  by_cases eq : r=q
  · omega
  · exact (child.members r (Finset.mem_erase.mpr ⟨eq,hr⟩)).2.2.2.2.2.le

#print axioms six
end Core3139LeafOdd
