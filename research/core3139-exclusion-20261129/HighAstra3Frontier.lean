import HighAstra3Refined
import HighAstra3F43
import HighAstra3T43

namespace Core3139HighClosure.Next
open Core3139Prefix Core3139LowFrontier Core3139HighFactors Core3139SmallRows
open Core3139ExponentCover

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option Elab.async false

/-- Ordered residual prefixes after 7, 11, and 13. -/
def frontier (b : Bool) : List (List ℕ) :=
  if b then [[17,1663],[17,1951],[17,2287],[17,2683],[17,3613],[17,4447],
    [43,47],[43,71,103],[43,103,127]]
  else [[17,67],[17,103],[17,127],[43,47,103,127]]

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
    · have ne : q≠4861 := by
        rintro rfl
        exact Refined.exclude4861 lo hi (advance N pref)
      simpa [options,frontier,ne] using hq
  · obtain ⟨h43,_,least⟩ := h
    have K := (present_child N h43 least).2.2.2
    cases b
    · rw [show take (reducedState false) 43=F43.state by apply state_eq <;> decide +kernel] at K
      obtain ⟨p,mem,hp⟩ := F43.checked lo hi K
      simp only [F43.paths,List.mem_singleton] at mem
      subst p
      exact ⟨[43,47,103,127],by decide, h43,least,hp⟩
    · rw [show take (reducedState true) 43=T43.state by apply state_eq <;> decide +kernel] at K
      obtain ⟨p,mem,hp⟩ := T43.checked lo hi K
      refine ⟨43::p,?_,h43,least,hp⟩
      simp only [T43.paths,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> decide

/-- Both directions use the same target and terminal condition. -/
theorem exact_reduction (b : Bool) :
    excludes true (Core3139HighFactors.forbidden b) 170 (start b) ↔
    ∀ p ∈ frontier b, excludes true (reducedForbidden b) 170 (after (reducedState b) p) := by
  constructor
  · intro whole p hp T R lo hi M
    have nonempty : p≠[] := by
      rintro rfl
      cases b <;> simp [frontier] at hp
    have bridge : after (reducedState b) p = after (start b) ([7,11,13]++p) := by
      cases p with
      | nil => contradiction
      | cons q ps => rfl
    have legalPath : legal (Core3139HighFactors.forbidden b) (start b) ([7,11,13]++p)=true := by
      cases b
      · simp only [frontier,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl
        · exact Legal.okF7_11_13_17_67
        · exact Legal.okF7_11_13_17_103
        · exact Legal.okF7_11_13_17_127
        · exact Legal.okF7_11_13_43_47_103_127
      · simp only [frontier,if_true,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Legal.okT7_11_13_17_1663
        · exact Legal.okT7_11_13_17_1951
        · exact Legal.okT7_11_13_17_2287
        · exact Legal.okT7_11_13_17_2683
        · exact Legal.okT7_11_13_17_3613
        · exact Legal.okT7_11_13_17_4447
        · exact Legal.okT7_11_13_43_47
        · exact Legal.okT7_11_13_43_71_103
        · exact Legal.okT7_11_13_43_103_127
    rw [bridge] at M
    have parentF : Model true (Core3139HighFactors.forbidden b) T
        (after (start b) ([7,11,13]++p)) R := by
      refine {M with members := ?_}
      intro r hr
      obtain ⟨pr,n2,n3,nd,nF,prev⟩ := M.members r hr
      exact ⟨pr,n2,n3,nd,fun mem => nF (by simp [reducedForbidden,mem]),prev⟩
    obtain ⟨S,old⟩ := Next.restore legalPath parentF
    exact whole lo hi old
  · intro leaves T R lo hi M
    obtain ⟨p,hp,h⟩ := forced b lo hi M
    exact leaves p hp lo hi (advance (conditioned b lo hi M) h)


open Core3139Rows Core3139SeedRows Core3139LowSeed

/-- Substitute the thirteen ordered high prefixes directly into the six-row reduction. -/
theorem remaining_rows_iff : RemainingRows ↔
    (∀ r : Row, excludes false r.forbidden r.precision r.state) ∧
    excludes false (insert 31 spent) 80 baseState ∧
    ∀ b p, p∈frontier b → excludes true (reducedForbidden b) 170 (after (reducedState b) p) := by
  constructor
  · intro h
    refine ⟨h.low,h.without31,?_⟩
    intro b
    cases b
    · exact (exact_reduction false).mp h.highWithout61
    · exact (exact_reduction true).mp h.highWith61
  · rintro ⟨low,without31,high⟩
    exact ⟨low,without31,(exact_reduction false).mpr (high false),(exact_reduction true).mpr (high true)⟩

end Core3139HighClosure.Next
#print axioms Core3139HighClosure.Next.forced
#print axioms Core3139HighClosure.Next.exact_reduction
#print axioms Core3139HighClosure.Next.remaining_rows_iff
