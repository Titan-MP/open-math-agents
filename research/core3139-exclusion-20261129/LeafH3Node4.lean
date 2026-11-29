import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix4 : List ℕ := [7,13,47,103,127]
def next4 : List ℕ := [191,277,281,383]

theorem next4_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix4) R) :
    ∃ q ∈ next4, Prefix R [q] := by
  apply subcover prefix4 [(3,1),(31,1),(139,2),(47,1),(103,1),(127,1)] ⟨127,1104717802371,562949953421312,283912475209347,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next4 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
