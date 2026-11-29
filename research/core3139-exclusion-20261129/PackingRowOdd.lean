import AstraSuffixPacking
import AstraLowRows

/-! A single packed root-loss estimate excludes one of the eight registered
depth-five odd-31 prefixes.  The interval can be widened to ten bits for
this computation. -/
namespace Core3139PackingRow
open Core3139Prefix Core3139Candidates Core3139Search Core3139SmallRows
open Core3139LowSeed Core3139ExponentCover Core3139LowFrontier

def oddPath : List ℕ := [7,11,13,61,103]
def oddStock : Stock := [(3,2),(139,2),(11,1),(61,1),(103,1)]
def oddLeaf : State := after Row.odd31.state oddPath

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem packed_odd :
    Core3139Packing.reject Row.odd31.forbidden (numerator 10) (2^10) 1 6 3
      oddStock oddLeaf = true := by decide +kernel

theorem unpacked_odd :
    Core3139Packing.reject Row.odd31.forbidden (numerator 10) (2^10) 1 6 0
      oddStock oddLeaf = false := by decide +kernel

/-- This one node excludes all completions of the depth-five prefix,
at the full precision used by the original exponent cover. -/
theorem excludes_odd_61_103 :
    excludes false Row.odd31.forbidden Row.odd31.precision oddLeaf := by
  intro T R lo _ M
  have lower : ((numerator 10:ℕ):ℚ)/(2^10:ℕ) ≤ T :=
    le_trans (by decide +kernel) lo
  have no := Core3139Packing.reject_sound (by decide : 0<numerator 10)
    (by decide : 0<2^10) lower 1 6 3 oddStock oddLeaf R
    (by decide +kernel) (by decide +kernel) M
  exact Bool.noConfusion (no.symm.trans packed_odd)

/-- Only the seven other listed odd-31 leaves remain for this row. -/
theorem odd31_of_seven (done : ∀ p∈odd31Paths, p≠oddPath →
    excludes false Row.odd31.forbidden Row.odd31.precision (after Row.odd31.state p)) :
    excludes false Row.odd31.forbidden Row.odd31.precision Row.odd31.state := by
  apply odd31_of_leaves
  intro p hp
  by_cases h : p=oddPath
  · exact h ▸ excludes_odd_61_103
  · exact done p hp h

end Core3139PackingRow
