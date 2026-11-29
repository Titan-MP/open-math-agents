import Astra4With61Reduction
import Astra4With61PackedQ43x103x127
import Astra4With61ReservedQ43x71x103

namespace Core3139HighClosure.Next.Astra4With61Frontier7
open Core3139Prefix Core3139LowFrontier Core3139HighFactors Astra4With61

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem excluded43x103x127 : Leaf [43,103,127] := by
  intro T R lo hi M
  change Model true (reducedForbidden true) T (after (start true) [7,11,13,43,103,127]) R at M
  rw [Legal.stT7_11_13_43_103_127] at M
  exact Astra4With61PackedQ43x103x127.excluded lo hi M

theorem excluded43x71x103 : Leaf [43,71,103] := by
  intro T R lo hi M
  change Model true (reducedForbidden true) T (after (start true) [7,11,13,43,71,103]) R at M
  rw [Legal.stT7_11_13_43_71_103] at M
  exact Astra4With61ReservedQ43x71x103.excluded lo hi M

def closed : List (List ℕ) := [[43,103,127],[43,71,103]]
def paths : List (List ℕ) := [[17,1663],[17,1951],[17,2287],[17,2683],[17,3613],[17,4447],[43,47]]

theorem closed_leaves : ∀ p∈closed, Leaf p := by
  intro p hp
  simp only [closed,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact excluded43x103x127
  · exact excluded43x71x103

theorem paths_eq : remaining closed = paths := by decide +kernel

theorem exact_reduction : Astra4With61.Row ↔ ∀ p∈paths, Leaf p := by
  rw [←paths_eq]
  exact exact_after_exclusions closed_leaves

theorem forced {T : ℚ} {R : Finset ℕ} (lo : (L:ℚ)/U≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden true) T (start true) R) :
    ∃ p∈paths, Prefix (((R.erase 7).erase 11).erase 13) p := by
  rw [←paths_eq]
  exact forced_after_exclusions closed_leaves lo hi M

end Core3139HighClosure.Next.Astra4With61Frontier7
