import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix3 : List ℕ := [7,13,47,61,277]
def next3 : List ℕ := [281,311,383,487]

theorem next3_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix3) R) :
    ∃ q ∈ next3, Prefix R [q] := by
  apply subcover prefix3 [(3,1),(139,1),(13,1),(47,1),(61,1),(277,1)] ⟨277,4305135939,2199023255552,1106419936323,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next3 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
