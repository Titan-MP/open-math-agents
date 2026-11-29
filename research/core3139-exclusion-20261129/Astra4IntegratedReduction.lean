import H2Astra4Thirteen
import OddAstra4Stage6
import H3Astra4Twelve
import Astra4StrategyCombined

/-!
Integrate the fourth fixed-core frontier checkpoint with the literal R8.H2
finiteness target.  The three low interval rows are replaced by their exact
finite prefix obligations; the remaining arithmetic work is finiteness at the
68 explicit intermediate binary heights.
-/

namespace Core3139Astra4Integrated
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139SmallRows
open Core3139ExponentCover

theorem low_of_frontiers
    (odd : ∀ c : Core3139LeafOdd.Case, ∀ q ∈ Core3139OddNext.Astra4.remaining6 c,
      Core3139LeafOdd.Excluded (take (Core3139LeafOdd.Case.state c) q))
    (h2 : ∀ p ∈ Core3139HeightTwoLeaves.Astra4Thirteen.remainingPaths,
      Core3139HeightTwoLeaves.Empty (after Row.height2.state p))
    (h3 : ∀ p ∈ Core3139LeafH3.Astra4.Twelve.remaining,
      Core3139LeafH3.Reduced.Empty (after Row.height3with31.state p)) :
    ∀ r : Row, excludes false r.forbidden r.precision r.state := by
  intro r
  cases r with
  | odd31 =>
      intro T R lo hi M
      obtain ⟨c,q,hq,pref⟩ := Core3139OddNext.Astra4.six_of_6 lo hi M
      apply odd c q hq lo hi
      convert (advance M pref) using 1
      cases c <;> rfl
  | height2 =>
      exact Core3139HeightTwoLeaves.Astra4Thirteen.row_iff_remaining.mpr h2
  | height3with31 =>
      exact Core3139LeafH3.Astra4.Twelve.row_iff_remaining.mpr h3

/-- The literal registered R8.H2 target follows from 31 explicit low-prefix
obligations (6 odd, 13 height-two, 12 height-three) and finiteness at the 68
listed intermediate binary heights. -/
theorem finite_R8_of_frontiers_and_68_heights
    (odd : ∀ c : Core3139LeafOdd.Case, ∀ q ∈ Core3139OddNext.Astra4.remaining6 c,
      Core3139LeafOdd.Excluded (take (Core3139LeafOdd.Case.state c) q))
    (h2 : ∀ p ∈ Core3139HeightTwoLeaves.Astra4Thirteen.remainingPaths,
      Core3139HeightTwoLeaves.Empty (after Row.height2.state p))
    (h3 : ∀ p ∈ Core3139LeafH3.Astra4.Twelve.remaining,
      Core3139LeafH3.Reduced.Empty (after Row.height3with31.state p))
    (middle : ∀ t ∈ Core3139Astra4Strategy.intermediateHeights,
      (Core3139Astra4Strategy.exponentsAt t).Finite) :
    let c : ℕ := 3^7*139^2
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S,(1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite := by
  exact Core3139Astra4Strategy.finite_R8_of_68_heights
    (low_of_frontiers odd h2 h3) middle

#print axioms low_of_frontiers
#print axioms finite_R8_of_frontiers_and_68_heights
end Core3139Astra4Integrated
