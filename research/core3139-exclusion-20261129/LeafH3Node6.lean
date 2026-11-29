import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix6 : List ℕ := [7,13,61,71,127]
def next6 : List ℕ := [277]

theorem next6_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix6) R) :
    ∃ q ∈ next6, Prefix R [q] := by
  apply subcover prefix6 [(139,2),(13,1),(61,1),(71,1),(127,1)] ⟨127,138154443401,70368744177664,35505691954057,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next6 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
