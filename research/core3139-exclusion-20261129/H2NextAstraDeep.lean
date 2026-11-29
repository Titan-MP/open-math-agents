import LeafH2Step
import H2Wrap4347

/-! A three-step refinement of @Titan-MP's height-two row. The enclosing
five-prime frontier uses @ubuwaits' cutoff, @jakubkrcmar's capacity condition,
and @sanchan's 139-side shift chain. -/

namespace Core3139HeightTwoLeaves.NextDeep
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139Search Core3139Candidates
open Core3139Branch Core3139Gap Core3139ExponentCover

set_option maxHeartbeats 15000000
set_option maxRecDepth 65536
set_option Elab.async false

def stem : List ℕ := [7,11,13,43,103]
def suffixes : List (List ℕ) := [[127,257,277],[127,277,383]]
abbrev base := after Row.height2.state stem
def stock : Stock := [(3,1),(139,2),(43,1),(103,1)]

theorem state_at_stem : base = (⟨103, 3*139^2*43*103, 8589934592,4364208159,false⟩ : State) := by
  simp only [base,stem,after]
  rw [take_by_shift _ 7 3 1 (by decide) (by decide),
    take_by_shift _ 11 2 3 (by decide) (by decide),
    take_by_shift _ 13 1 7 (by decide) (by decide),
    take_by_shift _ 43 2 11 (by decide) (by decide),
    take_by_shift _ 103 3 13 (by decide) (by decide)]
  rfl

theorem reduced_cover : cover F l u 18 3 suffixes stock base = true := by
  rw [state_at_stem]
  decide +kernel

theorem forced_suffix {R : Finset ℕ} {T : ℚ}
    (lo : (l:ℚ)/u ≤ T) (hi : T<2) (M : Model false F T base R) :
    ∃ path ∈ suffixes, Prefix R path := by
  apply cover_sound (by decide : 0<l) (by decide : 0<u) lo hi 18 3
    (stock:=stock) (by rw [state_at_stem]; decide) (by decide +kernel) M reduced_cover

theorem exact_reduction : Empty base ↔ ∀ p∈suffixes, Empty (after base p) := by
  constructor
  · intro h p hp T R lo hi M
    have checked : ∀ p∈suffixes, legal F base p = true := by rw [state_at_stem]; decide +kernel
    obtain ⟨P,parent⟩ := restore (checked p hp) M
    exact h lo hi parent
  · intro h T R lo hi M
    obtain ⟨p,hp,pref⟩ := forced_suffix lo hi M
    exact h p hp lo hi (advance M pref)

#print axioms state_at_stem
#print axioms reduced_cover
#print axioms forced_suffix
#print axioms exact_reduction
end Core3139HeightTwoLeaves.NextDeep
