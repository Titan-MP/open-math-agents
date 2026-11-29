import H2NextAstraLeft
import H2NextAstraRight
import AstraLowOddBase

/-! The exact ninth-prime frontier for one of @Titan-MP's height-two leaves.
This combines @ubuwaits' interval cutoff, @jakubkrcmar's R8 capacity condition,
@sanchan's 139-side shift chain, and the previous 43,47 exclusion. -/
namespace Core3139HeightTwoLeaves.NextFour
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139ExponentCover
open NextDeep

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option Elab.async false

def suffixes4 : List (List ℕ) :=
  [[127,257,277,4111],[127,257,277,4447],
   [127,277,383,823],[127,277,383,1531]]

/-- Every model of the chosen leaf starts with one of these four ordered suffixes. -/
theorem forced_suffix4 {T : ℚ} {R : Finset ℕ}
    (lo : (l:ℚ)/u ≤ T) (hi : T<2) (M : Model false F T base R) :
    ∃ p∈suffixes4, Prefix R p := by
  obtain ⟨p,hp,pref⟩ := forced_suffix lo hi M
  simp only [suffixes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨q,hq,last⟩ := NextLeft.step (R:=remainder R [127, 257, 277]) lo hi (advance (s:=base) (path:=[127, 257, 277]) M pref)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨[127, 257, 277, 4111],by decide,prefix_append (R:=R) (p:=[127, 257, 277]) (q:=[4111]) pref last⟩
    · exact ⟨[127, 257, 277, 4447],by decide,prefix_append (R:=R) (p:=[127, 257, 277]) (q:=[4447]) pref last⟩
  · obtain ⟨q,hq,last⟩ := NextRight.step (R:=remainder R [127, 277, 383]) lo hi (advance (s:=base) (path:=[127, 277, 383]) M pref)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨[127, 277, 383, 823],by decide,prefix_append (R:=R) (p:=[127, 277, 383]) (q:=[823]) pref last⟩
    · exact ⟨[127, 277, 383, 1531],by decide,prefix_append (R:=R) (p:=[127, 277, 383]) (q:=[1531]) pref last⟩

#print axioms forced_suffix4
end Core3139HeightTwoLeaves.NextFour
