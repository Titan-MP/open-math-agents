import H3NextFrontier
import H3Astra2P0Q9887
import H3Astra2P0Q11467
import H3Astra2P0Q17791
import H3Astra2P1Q1663
import H3Astra2P1Q1667
import H3Astra2P1Q1951
import H3Astra2P4Q383
import H3Astra2P7Q277

namespace Core3139LeafH3.TableFrontier
open Core3139Prefix Core3139LowSeed Core3139LowFrontier Core3139ExponentCover Core3139SmallRows
open Reduced

def closedPaths : List (List ℕ) := [
  [7,13,47,61,103,9887],
  [7,13,47,61,103,11467],
  [7,13,47,61,103,17791],
  [7,13,47,61,127,1663],
  [7,13,47,61,127,1667],
  [7,13,47,61,127,1951],
  [7,13,47,103,127,383],
  [7,13,61,103,127,277]]

def remaining : List (List ℕ) := frontier.filter (fun p => p ∉ closedPaths)

theorem closed_leaf {p : List ℕ} (hp : p ∈ closedPaths) : Empty (after row.state p) := by
  simp only [closedPaths,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @exclude0_9887
  · exact @exclude0_11467
  · exact @exclude0_17791
  · exact @exclude1_1663
  · exact @exclude1_1667
  · exact @exclude1_1951
  · exact @exclude4_383
  · exact @exclude7_277

theorem row_iff_remaining : Empty row.state ↔ ∀ p ∈ remaining, Empty (after row.state p) := by
  rw [row_iff_frontier]
  constructor
  · intro all p hp
    exact @all p (List.mem_filter.mp hp).1
  · intro rest p hp T R lo hi M
    by_cases closed : p∈closedPaths
    · exact closed_leaf closed lo hi M
    · exact rest p (List.mem_filter.mpr ⟨hp,by simpa using closed⟩) lo hi M

theorem remaining_prefix {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T row.state R) :
    ∃ p ∈ remaining, Prefix R p := by
  obtain ⟨p,hp,pref⟩ := frontier_prefix lo hi M
  have alive : p ∉ closedPaths := fun dead =>
    closed_leaf dead lo hi (advance (path:=p) M pref)
  exact ⟨p,List.mem_filter.mpr ⟨hp,by simpa using alive⟩,pref⟩

theorem remaining_size : remaining.length = 16 ∧ remaining.Nodup ∧
    remaining.all (fun p => p.length = 6) = true := by decide +kernel

#print axioms closed_leaf
#print axioms row_iff_remaining
#print axioms remaining_prefix
#print axioms remaining_size
end Core3139LeafH3.TableFrontier
