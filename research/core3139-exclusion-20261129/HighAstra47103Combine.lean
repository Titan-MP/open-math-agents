import HighClosureChoice
import HighClosure47Split
import HighClosure47Tree
import HighClosure47Q127

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139Search Core3139SmallRows Core3139HighFactors Core3139PackingRow Core3139Candidates

private theorem state_eq (s t : State) (a : s.previous=t.previous) (b : s.stock=t.stock)
    (c : s.num=t.num) (d : s.den=t.den) (e : s.seen=t.seen) : s=t := by
  cases s; cases t; simp_all

/-- No tracked model survives the least-prime choice 47 in the row with 61. -/
theorem exclude47_of (closed : Core3139HighClosure.Tree.Excluded (take FortySeven.point 103)) {R : Finset ℕ} {T : ℚ} (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (reducedForbidden true) T FortySeven.point R) : False := by
  obtain ⟨q,hq,child⟩ := FortySeven.split lo hi M
  rcases hq with rfl|rfl
  · exact closed lo hi child
  · apply FortySeven.close_branch (stock:=Q127.st) (fuel:=7)
      (by decide +kernel) (by decide +kernel) _ lo hi child
    unfold FortySeven.branch
    rw [show take FortySeven.point 127=Q127.point by apply state_eq <;> decide +kernel]
    exact Q127.reject

/-- Both original 170-bit tracked rows force 17 or 43 as the least
prime remaining after 7, 11, and 13. The two alternatives are disjoint. -/
theorem exclusive_of (closed : Core3139HighClosure.Tree.Excluded (take FortySeven.point 103)) (b : Bool) {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden b) T (start b) R) :
    let U := ((R.erase 7).erase 11).erase 13
    (17∈U ∧ 43∉U ∧ ∀ r∈U,17≤r) ∨ (43∈U ∧ 17∉U ∧ ∀ r∈U,43≤r) := by
  let U := ((R.erase 7).erase 11).erase 13
  have N := conditioned b lo hi M
  obtain ⟨q,menu,member,minimal⟩ := Choice.least_high b lo hi M
  have options : q=17 ∨ q=43 := by
    cases b
    · simpa [Choice.first] using menu
    · simp [Choice.first] at menu
      rcases menu with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · subst q
        exact (exclude47_of closed lo hi (present_child N member minimal).2.2.2).elim
  rcases options with rfl|rfl
  · refine Or.inl ⟨member,?_,minimal⟩
    intro h43
    have K := condition17 b N member
    have m43 : 43∈U.erase 17 := Finset.mem_erase.mpr ⟨by decide,h43⟩
    have bound := ((raised_model K hi).members 43 m43).2.2.2.2.2
    change massFloor (post17 b)<43 at bound
    exact (by cases b <;> decide +kernel : ¬massFloor (post17 b)<43) bound
  · exact Or.inr ⟨member,fun h => (by decide : ¬43≤17) (minimal 17 h),minimal⟩

end Core3139HighClosure.Astra47103
#print axioms Core3139HighClosure.Astra47103.exclusive_of
