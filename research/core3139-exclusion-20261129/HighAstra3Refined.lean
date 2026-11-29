import HighAstra3Baseline
import HighAstra3T174861

namespace Core3139HighClosure.Next.Refined
open Core3139Prefix Core3139HighFactors Core3139ExponentCover Core3139LowFrontier

/-- Delete the certified-impossible 17, 4861 continuation in the row with 61. -/
def frontier (b : Bool) := (Baseline.frontier b).filter fun p => !(b && decide (p=[17,4861]))

theorem exclude4861 : excludes true (reducedForbidden true) 170 (after (reducedState true) [17,4861]) := by
  intro T R lo hi M
  have eq : after (reducedState true) [17,4861] = after (start true) [7,11,13,17,4861] := rfl
  rw [eq,Legal.stT7_11_13_17_4861] at M
  obtain ⟨p,h,_⟩ := T174861.checked lo hi M
  contradiction

theorem exact_reduction (b : Bool) :
    excludes true (Core3139HighFactors.forbidden b) 170 (start b) ↔
    ∀ p∈frontier b, excludes true (reducedForbidden b) 170 (after (reducedState b) p) := by
  rw [Baseline.exact_reduction]
  constructor
  · intro all p hp
    exact all p (List.mem_filter.mp hp).1
  · intro remain p hp
    by_cases e : b=true ∧ p=[17,4861]
    · rcases e with ⟨rfl,rfl⟩
      intro lo hi M
      exact exclude4861 lo hi M
    · exact remain p (List.mem_filter.mpr ⟨hp,by cases b <;> simp_all⟩)

theorem forced (b : Bool) {R : Finset ℕ} {T : ℚ} (lo : (L:ℚ)/U≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden b) T (start b) R) :
    ∃ p∈frontier b, Prefix (((R.erase 7).erase 11).erase 13) p := by
  obtain ⟨p,hp,h⟩ := Baseline.forced b lo hi M
  refine ⟨p,List.mem_filter.mpr ⟨hp,?_⟩,h⟩
  have no : ¬(b=true ∧ p=[17,4861]) := by
    rintro ⟨rfl,rfl⟩
    exact exclude4861 lo hi (advance (conditioned true lo hi M) h)
  cases b <;> simp_all
end Core3139HighClosure.Next.Refined
#print axioms Core3139HighClosure.Next.Refined.exclude4861
#print axioms Core3139HighClosure.Next.Refined.exact_reduction
#print axioms Core3139HighClosure.Next.Refined.forced
