import LeafH3Base
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def prefix0 : List ℕ := [7,13,47,61,103]
def next0 : List ℕ := [4943,6143,8191,9887,11467,13183,17791]

theorem next0_forced {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state prefix0) R) :
    ∃ q ∈ next0, Prefix R [q] := by
  apply subcover prefix0 [(3,1),(139,2),(47,1),(61,1),(103,1)] ⟨103,17116531863,8796093022208,4398948688791,false⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next0 13 ?_ lo hi M
  decide +kernel

end Core3139LeafH3
