import LeafH3Base

namespace Core3139LeafH3
open Core3139Prefix Core3139LowSeed Core3139Candidates Core3139LowFrontier
open Core3139ExponentCover Core3139SmallRows Core3139Search

theorem by_coarse (p : List ℕ) (st : Stock) (s : State) (hs : after row.state p = s)
    (hstock : stockValue st = s.stock) (pr : ∀ e∈st, e.1.Prime) (fuel : ℕ)
    (run : coarse row.forbidden (numerator row.precision) (2^row.precision) fuel st s = true) :
    excludes false row.forbidden row.precision (after row.state p) := by
  intro T R lo hi M
  rw [hs] at M
  have no := check_sound (by decide : 0<numerator row.precision) (Nat.two_pow_pos _) lo hi
    (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl) fuel
    hstock pr M
  exact Bool.noConfusion (no.symm.trans run)

end Core3139LeafH3
