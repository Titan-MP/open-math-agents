import AstraLowFrontier

/-! Ordered prefixes of @Titan-MP's fixed-core height2 row, using
@ubuwaits' integer cutoff and the certified residual support search. -/
namespace Core3139LowFrontier
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover

def height2Paths : List (List ℕ) :=
  [[7,11,13,31,61],
   [7,11,13,31,103],
   [7,11,13,31,127],
   [7,11,13,43,47],
   [7,11,13,43,103]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem height2_checked :
    cover Row.height2.forbidden (numerator Row.height2.precision) (2^Row.height2.precision)
      25 5 height2Paths Row.height2.stock Row.height2.state = true := by decide +kernel

theorem height2_prefix {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator Row.height2.precision : ℕ):ℚ)/(2^Row.height2.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false Row.height2.forbidden T Row.height2.state R) :
    ∃ path ∈ height2Paths, Prefix R path :=
  cover_sound (by decide) (by decide) lo hi _ _ rfl (by decide +kernel) M height2_checked

theorem height2_of_leaves
    (leaves : ∀ path ∈ height2Paths, excludes false Row.height2.forbidden
      Row.height2.precision (after Row.height2.state path)) :
    excludes false Row.height2.forbidden Row.height2.precision Row.height2.state := by
  intro T R lo hi M
  obtain ⟨path,hp,h⟩ := height2_prefix lo hi M
  exact leaves path hp lo hi (advance M h)

end Core3139LowFrontier
