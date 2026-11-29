import AstraLowRows
import AstraSuffixPacking

/-! The odd-with-31 row of the fixed-core certificate uses the interval
and increasing-prime enumeration of @ubuwaits, @jakubkrcmar's capacity
constraint, and @Titan-MP's row data. -/
namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

abbrev row := Row.odd31
def state (a b : ℕ) := after row.state [7,11,13,a,b]
abbrev Excluded (s : State) := excludes false row.forbidden row.precision s

theorem of_coarse {s : State} (st : Stock) (fuel : ℕ)
    (v : stockValue st = s.stock) (p : ∀ e∈st,e.1.Prime)
    (ok : coarse row.forbidden (numerator row.precision) (2^row.precision) fuel st s = true) :
    Excluded s := by
  intro T R lo hi M
  have h := check_sound (by decide : 0<numerator row.precision) (Nat.two_pow_pos _)
    lo hi (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl) fuel v p M
  exact Bool.noConfusion (h.symm.trans ok)

theorem of_pack {s : State} (st : Stock) (depth mult fuel : ℕ)
    (v : stockValue st = s.stock) (p : ∀ e∈st,e.1.Prime)
    (ok : Core3139Packing.reject row.forbidden (numerator row.precision) (2^row.precision)
      depth mult fuel st s = true) : Excluded s := by
  intro T R lo _ M
  have h := Core3139Packing.reject_sound (by decide : 0<numerator row.precision)
    (Nat.two_pow_pos _) lo depth mult fuel st s R v p M
  exact Bool.noConfusion (h.symm.trans ok)

end Core3139LeafOdd
