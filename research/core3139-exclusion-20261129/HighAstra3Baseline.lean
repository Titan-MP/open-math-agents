import HighAstra3Force
import HighAstra3Legal
namespace Core3139HighClosure.Next.Baseline
open Core3139Prefix Core3139HighFactors Core3139ExponentCover Core3139LowFrontier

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
      · simp only [frontier,Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Legal.okF7_11_13_17_67
        · exact Legal.okF7_11_13_17_103
        · exact Legal.okF7_11_13_17_127
        · exact Legal.okF7_11_13_43_47
        · exact Legal.okF7_11_13_43_71
        · exact Legal.okF7_11_13_43_103
        · exact Legal.okF7_11_13_43_127
      · simp only [frontier,Bool.false_eq_true,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Legal.okT7_11_13_17_1663
        · exact Legal.okT7_11_13_17_1951
        · exact Legal.okT7_11_13_17_2287
        · exact Legal.okT7_11_13_17_2683
        · exact Legal.okT7_11_13_17_3613
        · exact Legal.okT7_11_13_17_4447
        · exact Legal.okT7_11_13_17_4861
        · exact Legal.okT7_11_13_43_47
        · exact Legal.okT7_11_13_43_71
        · exact Legal.okT7_11_13_43_103
        · exact Legal.okT7_11_13_43_127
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

end Core3139HighClosure.Next.Baseline
#print axioms Core3139HighClosure.Next.Baseline.forced
#print axioms Core3139HighClosure.Next.Baseline.exact_reduction
