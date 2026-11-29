import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix2 : List ℕ := [7,13,47,61,191]
def next2 : List ℕ := [277,487]

theorem next2_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix2) R) :
    ∃ q ∈ next2, Prefix R [q] := by
  apply subcover prefix2 [(139,2),(13,1),(47,1),(61,1),(191,1)] ⟨191,137541581281,70368744177664,35348186389217,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next2 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
