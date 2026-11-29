import AstraLowOdd
import AstraLowHeightTwo
import AstraLowHeightThree
import AstraLowReverse

/-!
Exact reduction of the three low-seed fields in the fixed-core exponent
cover to explicit depth-five leaves. The original row parameters are from
@Titan-MP's certificate. The proof uses the R8 capacity of @jakubkrcmar
and the interval enumeration of @ubuwaits.
-/
namespace Core3139LowFrontier
open Core3139Prefix Core3139LowSeed Core3139SmallRows Core3139ExponentCover

def paths : Row → List (List ℕ)
  | .odd31 => odd31Paths
  | .height2 => height2Paths
  | .height3with31 => height3with31Paths

theorem row_prefix {r : Row} {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator r.precision : ℕ):ℚ)/(2^r.precision:ℕ) ≤ T) (hi : T<2)
    (M : Model false r.forbidden T r.state R) : ∃ p ∈ paths r, Prefix R p := by
  cases r with
  | odd31 => exact odd31_prefix lo hi M
  | height2 => exact height2_prefix lo hi M
  | height3with31 => exact height3with31_prefix lo hi M

theorem legal_paths (r : Row) : (paths r).all (legal r.forbidden r.state) = true := by
  cases r <;> decide +kernel

/-- Excluding the original low-seed interval is equivalent to excluding
each listed leaf, using the same forbidden set, precision and target. -/
theorem row_iff_leaves (r : Row) : excludes false r.forbidden r.precision r.state ↔
    ∀ p ∈ paths r, excludes false r.forbidden r.precision (after r.state p) := by
  constructor
  · intro parent p hp
    exact exclusion_at_leaf (List.all_eq_true.mp (legal_paths r) p hp) parent
  · intro leaves T R lo hi M
    obtain ⟨p,hp,h⟩ := row_prefix lo hi M
    exact leaves p hp lo hi (advance M h)

end Core3139LowFrontier
