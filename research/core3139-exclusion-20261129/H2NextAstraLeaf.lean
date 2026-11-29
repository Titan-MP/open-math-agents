import H2NextAstraLegal

namespace Core3139HeightTwoLeaves.NextFour
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139ExponentCover
open NextDeep
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option Elab.async false

/-- The target is preserved in both directions of the reduction. -/
theorem model_iff_suffix4 {T : ℚ} (lo : (l:ℚ)/u ≤ T) (hi : T<2) :
    (∃ R, Model false F T base R) ↔ ∃ p∈suffixes4, ∃ R, Model false F T (after base p) R := by
  constructor
  · rintro ⟨R,M⟩
    obtain ⟨p,hp,pref⟩ := forced_suffix4 lo hi M
    exact ⟨p,hp,_,advance (path:=p) (s:=base) M pref⟩
  · rintro ⟨p,hp,R,M⟩
    exact restore (path:=p) (s:=base) (suffixes_legal p hp) M

theorem leaf_iff_four : Empty base ↔ ∀ p∈suffixes4, Empty (after base p) := by
  constructor
  · intro h p hp T R lo hi M
    obtain ⟨_,parent⟩ := restore (path:=p) (s:=base) (suffixes_legal p hp) M
    exact h lo hi parent
  · intro h T R lo hi M
    obtain ⟨p,hp,pref⟩ := forced_suffix4 lo hi M
    exact h p hp lo hi (advance (path:=p) (s:=base) M pref)

#print axioms model_iff_suffix4
#print axioms leaf_iff_four
end Core3139HeightTwoLeaves.NextFour
