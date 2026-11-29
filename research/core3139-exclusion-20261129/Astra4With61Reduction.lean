import HighAstra3Frontier

namespace Core3139HighClosure.Next.Astra4With61
open Core3139Prefix Core3139LowFrontier Core3139HighFactors Core3139ExponentCover

abbrev Leaf (p : List ℕ) :=
  excludes true (reducedForbidden true) 170 (after (reducedState true) p)

abbrev Row := excludes true (Core3139HighFactors.forbidden true) 170 (start true)

def remaining (closed : List (List ℕ)) :=
  (Next.frontier true).filter (fun p => decide (p ∉ closed))

theorem exact_after_exclusions {closed : List (List ℕ)} (proof : ∀ p∈closed, Leaf p) :
    Row ↔ ∀ p∈remaining closed, Leaf p := by
  unfold Row
  rw [Next.exact_reduction true]
  constructor
  · intro h p hp
    exact h p (List.mem_filter.mp hp).1
  · intro h p hp
    by_cases mem : p∈closed
    · exact proof p mem
    · exact h p (List.mem_filter.mpr ⟨hp,decide_eq_true mem⟩)

theorem forced_after_exclusions {closed : List (List ℕ)} (proof : ∀ p∈closed, Leaf p)
    {R : Finset ℕ} {T : ℚ} (lo : (L:ℚ)/U≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden true) T (start true) R) :
    ∃ p∈remaining closed, Prefix (((R.erase 7).erase 11).erase 13) p := by
  obtain ⟨p,hp,h⟩ := Next.forced true lo hi M
  have live : p∉closed := fun hc => proof p hc lo hi (advance (conditioned true lo hi M) h)
  exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true live⟩,h⟩

end Core3139HighClosure.Next.Astra4With61
#print axioms Core3139HighClosure.Next.Astra4With61.exact_after_exclusions
#print axioms Core3139HighClosure.Next.Astra4With61.forced_after_exclusions
