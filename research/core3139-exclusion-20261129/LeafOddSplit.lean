import LeafOddBase
import AstraNo31Frontier

namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier Core3139AstraNo31

abbrev Interval (T : ℚ) := ((numerator row.precision : ℕ):ℚ)/(2^row.precision:ℕ) ≤ T
def Next (s : State) (qs : Finset ℕ) : Prop :=
  ∀ {R T}, Interval T → T<2 → Model false row.forbidden T s R →
    ∃ q∈qs, q∈R ∧ Model false row.forbidden T (take s q) (R.erase q)

theorem of_branches {s : State} (qs : Finset ℕ) (st : Stock) (fuel : ℕ)
    (v : stockValue st = s.stock) (p : ∀ e∈st,e.1.Prime)
    (hlt : 2^row.precision*s.num < numerator row.precision*s.den)
    (run : branches row.forbidden qs row.precision fuel st s = true) : Next s qs := by
  intro R T lo hi M
  exact branches_sound lo hi hlt v p run M

theorem excluded_split {s : State} {qs : Finset ℕ} (h : Next s qs)
    (next : ∀ q∈qs, Excluded (take s q)) : Excluded s := by
  intro T R lo hi M
  obtain ⟨q,hq,_,child⟩ := h lo hi M
  exact next q hq lo hi child

end Core3139LeafOdd
