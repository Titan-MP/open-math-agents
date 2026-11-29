import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix5 : List ℕ := [7,13,61,71,103]
def next5 : List ℕ := [277,283]

theorem next5_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix5) R) :
    ∃ q ∈ next5, Prefix R [q] := by
  apply subcover prefix5 [(139,2),(61,1),(71,1),(103,1)] ⟨103,8618962853,4398046511104,2215073453221,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next5 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
