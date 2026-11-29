import AstraLowFrontier

/-! Ordered prefixes of @Titan-MP's fixed-core height3with31 row, using
@ubuwaits' integer cutoff and the certified residual support search. -/
namespace Core3139LowFrontier
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover

def height3with31Paths : List (List ℕ) :=
  [[7,13,47,61,103],
   [7,13,47,61,127],
   [7,13,47,61,191],
   [7,13,47,61,277],
   [7,13,47,103,127],
   [7,13,61,71,103],
   [7,13,61,71,127],
   [7,13,61,103,127]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem height3with31_checked :
    cover Row.height3with31.forbidden (numerator Row.height3with31.precision) (2^Row.height3with31.precision)
      25 5 height3with31Paths Row.height3with31.stock Row.height3with31.state = true := by decide +kernel

theorem height3with31_prefix {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator Row.height3with31.precision : ℕ):ℚ)/(2^Row.height3with31.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false Row.height3with31.forbidden T Row.height3with31.state R) :
    ∃ path ∈ height3with31Paths, Prefix R path :=
  cover_sound (by decide) (by decide) lo hi _ _ rfl (by decide +kernel) M height3with31_checked

theorem height3with31_of_leaves
    (leaves : ∀ path ∈ height3with31Paths, excludes false Row.height3with31.forbidden
      Row.height3with31.precision (after Row.height3with31.state path)) :
    excludes false Row.height3with31.forbidden Row.height3with31.precision Row.height3with31.state := by
  intro T R lo hi M
  obtain ⟨path,hp,h⟩ := height3with31_prefix lo hi M
  exact leaves path hp lo hi (advance M h)

end Core3139LowFrontier
