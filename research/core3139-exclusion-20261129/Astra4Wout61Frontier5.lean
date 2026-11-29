import Astra4Wout61A
import Astra4Wout61B
import Astra4Wout61C
import Astra4Wout61D
import HighAstra3Frontier
import AstraLowOddBase
import Astra4Wout61A571

namespace Core3139HighClosure.Next.Astra4Wout61.Frontier5
open Core3139Prefix Core3139HighFactors Core3139LowFrontier Core3139ExponentCover
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

def children : List ℕ → List (List ℕ)
  | [17,67] => [[991]]
  | [17,103] => [[271,541],[277]]
  | [17,127] => [[271]]
  | [43,47,103,127] => [[191,277]]
  | _ => []

def frontier := (Next.frontier false).flatMap fun a => (children a).map (a ++ ·)

theorem frontier_eq : frontier = [[17,67,991],[17,103,271,541],[17,103,277],[17,127,271],[43,47,103,127,191,277]] := rfl

theorem exclude_17_67_571 : excludes true (reducedForbidden false) 170
    (after (reducedState false) [17,67,571]) := by
  intro T R lo hi M
  obtain ⟨p,h,_⟩ := A571.checked lo hi M
  contradiction

private theorem extend (a : List ℕ) (ha : a∈Next.frontier false) {T : ℚ} {R : Finset ℕ}
    (lo : (L:ℚ)/U≤T) (hi : T<2)
    (M : Model true (reducedForbidden false) T (after (reducedState false) a) R) :
    ∃ t∈children a, Prefix R t := by
  simp only [Next.frontier,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · obtain ⟨t,ht,hp⟩ := A.checked lo hi M
    simp only [A.paths,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · have leaf := advance M hp
      exact (exclude_17_67_571 lo hi leaf).elim
    · exact ⟨[991],by decide,hp⟩
  · exact B.checked lo hi M
  · exact C.checked lo hi M
  · exact D.checked lo hi M

private theorem after_append (s : State) (a t : List ℕ) :
    after s (a++t) = after (after s a) t := by
  induction a generalizing s with
  | nil => rfl
  | cons q a ih => exact ih (take s q)

private theorem legal_children (a : List ℕ) (ha : a∈Next.frontier false) (t : List ℕ)
    (ht : t∈children a) :
    legal (reducedForbidden false) (after (reducedState false) a) t = true := by
  simp only [Next.frontier,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · change t∈[[991]] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    decide +kernel
  · change t∈[[271,541],[277]] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> decide +kernel
  · change t∈[[271]] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    decide +kernel
  · change t∈[[191,277]] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    decide +kernel

theorem forced {T : ℚ} {R : Finset ℕ} (lo : (L:ℚ)/U≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden false) T (start false) R) :
    ∃ p∈frontier, Prefix (((R.erase 7).erase 11).erase 13) p := by
  obtain ⟨a,ha,hp⟩ := Next.forced false lo hi M
  obtain ⟨t,ht,hs⟩ := extend a ha lo hi (advance (conditioned false lo hi M) hp)
  exact ⟨a++t,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,prefix_append hp hs⟩

theorem exact_reduction : excludes true (Core3139HighFactors.forbidden false) 170 (start false) ↔
    ∀ p∈frontier, excludes true (reducedForbidden false) 170 (after (reducedState false) p) := by
  rw [Next.exact_reduction]
  constructor
  · intro parent p hp T R lo hi M
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    rw [after_append] at M
    obtain ⟨P,old⟩ := Next.restore (legal_children a ha t ht) M
    exact parent a ha lo hi old
  · intro leaves a ha T R lo hi M
    obtain ⟨t,ht,hp⟩ := extend a ha lo hi M
    have h := advance M hp
    rw [←after_append] at h
    exact leaves (a++t) (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ht,rfl⟩⟩) lo hi h

#print axioms frontier_eq
#print axioms exclude_17_67_571
#print axioms forced
#print axioms exact_reduction
end Core3139HighClosure.Next.Astra4Wout61.Frontier5
