import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix7 : List ℕ := [7,13,61,103,127]
def next7 : List ℕ := [191,277,383]

theorem next7_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix7) R) :
    ∃ q ∈ next7, Prefix R [q] := by
  apply subcover prefix7 [(3,2),(139,2),(61,1),(103,1),(127,1)] ⟨127,138753162549,70368744177664,35659562775093,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next7 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
