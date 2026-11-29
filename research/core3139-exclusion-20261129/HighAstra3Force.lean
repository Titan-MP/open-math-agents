import HighAstra47103Closure
import HighAstra3Restore
import HighAstra3SmallF
import HighAstra3SmallT

namespace Core3139HighClosure.Next.Baseline
open Core3139Prefix Core3139LowFrontier Core3139HighFactors Core3139SmallRows
open Core3139ExponentCover

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option Elab.async false

/-- Ordered residual prefixes after 7, 11, and 13. -/
def frontier (b : Bool) : List (List ℕ) :=
  if b then [[17,1663],[17,1951],[17,2287],[17,2683],[17,3613],[17,4447],[17,4861],
    [43,47],[43,71],[43,103],[43,127]]
  else [[17,67],[17,103],[17,127],[43,47],[43,71],[43,103],[43,127]]

private theorem state_eq (s t : State) (a : s.previous=t.previous) (b : s.stock=t.stock)
    (c : s.num=t.num) (d : s.den=t.den) (e : s.seen=t.seen) : s=t := by
  cases s; cases t; simp_all

theorem forced {R : Finset ℕ} {T : ℚ} (b : Bool) (lo : (L:ℚ)/U≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden b) T (start b) R) :
    ∃ p∈frontier b, Prefix (((R.erase 7).erase 11).erase 13) p := by
  let V := ((R.erase 7).erase 11).erase 13
  have N := conditioned b lo hi M
  rcases Astra47103.exclusive_least b lo hi M with h|h
  · obtain ⟨h17,_,least⟩ := h
    have menu : ∃ q∈options b, q∈V.erase 17 ∧ ∀ r∈V.erase 17,q≤r := by
      cases b
      · exact Without61.first_prime lo hi N h17
      · exact With61.first_prime lo hi N h17
    obtain ⟨q,hq,hm,hmin⟩ := menu
    have pref : Prefix V [17,q] := ⟨h17,least,hm,hmin,True.intro⟩
    refine ⟨[17,q],?_,pref⟩
    cases b
    · simpa [options,frontier] using hq
    · simpa [options,frontier] using hq
  · obtain ⟨h43,_,least⟩ := h
    have K := (present_child N h43 least).2.2.2
    cases b
    · rw [show take (reducedState false) 43=SmallF.state by apply state_eq <;> decide +kernel] at K
      obtain ⟨p,mem,hp⟩ := SmallF.checked lo hi K
      refine ⟨43::p,?_,h43,least,hp⟩
      simp only [SmallF.paths,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> decide
    · rw [show take (reducedState true) 43=SmallT.state by apply state_eq <;> decide +kernel] at K
      obtain ⟨p,mem,hp⟩ := SmallT.checked lo hi K
      refine ⟨43::p,?_,h43,least,hp⟩
      simp only [SmallT.paths,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> decide

end Core3139HighClosure.Next.Baseline
#print axioms Core3139HighClosure.Next.Baseline.forced
