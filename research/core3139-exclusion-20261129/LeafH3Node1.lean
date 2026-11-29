import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix1 : List ℕ := [7,13,47,61,127]
def next1 : List ℕ := [563,751,761,1523,1663,1667,1951]

theorem next1_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix1) R) :
    ∃ q ∈ next1, Prefix R [q] := by
  apply subcover prefix1 [(3,1),(139,2),(13,1),(47,1),(61,1),(127,1)] ⟨127,274363049571,140737488355328,70511303739747,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next1 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
