import LeafH3Check

namespace Core3139LeafH3
open Core3139Prefix Core3139LowSeed Core3139Candidates Core3139LowFrontier
open Core3139ExponentCover Core3139SmallRows

theorem after_append (s : State) (a b : List ℕ) :
    after s (a++b) = after (after s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons q tail ih => exact ih (take s q)

theorem small_cover {p : List ℕ} {qs : List ℕ}
    (found : ∀ {R : Finset ℕ} {T : ℚ},
      ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T →
      T<2 → Model false row.forbidden T (after row.state p) R →
        ∃ q ∈ qs, Prefix R [q])
    (closed : ∀ q ∈ qs, excludes false row.forbidden row.precision (after row.state (p++[q]))) :
    excludes false row.forbidden row.precision (after row.state p) := by
  intro T R lo hi M
  obtain ⟨q,hq,pref⟩ := found lo hi M
  exact closed q hq lo hi (after_append .. ▸ advance M pref)

end Core3139LeafH3
