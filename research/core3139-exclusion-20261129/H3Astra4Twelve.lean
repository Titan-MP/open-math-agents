import H3Astra4TwelveB013
namespace Core3139LeafH3
open Core3139Prefix Core3139LowFrontier NextWitness Table
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open Astra4.TwelvePoints
theorem exclude0_13183 : Empty (after row.state [7,13,47,61,103,13183]) := by
  have eq : after row.state [7,13,47,61,103,13183] = p81.state := by decide +kernel
  rw [eq]
  apply @h81
  intro e he
  change e ∈ [(3,1),(139,2),(47,1),(61,1),(13183,1)] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num1

#print axioms exclude0_13183
end Core3139LeafH3

namespace Core3139LeafH3.Astra4.Twelve
open Core3139Prefix Core3139LowSeed Core3139LowFrontier Core3139ExponentCover Core3139SmallRows
open Reduced

def closedPaths : List (List ℕ) := [[7,13,47,61,103,13183]]

def remaining : List (List ℕ) := H3Astra3Thirteen.remaining.filter (fun p => p ∉ closedPaths)

theorem closed_leaf {p : List ℕ} (hp : p ∈ closedPaths) : Empty (after row.state p) := by
  simp only [closedPaths,List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p
  exact @exclude0_13183

theorem row_iff_remaining : Empty row.state ↔ ∀ p ∈ remaining, Empty (after row.state p) := by
  rw [H3Astra3Thirteen.row_iff_remaining]
  constructor
  · intro all p hp
    exact @all p (List.mem_filter.mp hp).1
  · intro rest p hp T R lo hi M
    by_cases closed : p∈closedPaths
    · exact closed_leaf closed lo hi M
    · exact rest p (List.mem_filter.mpr ⟨hp,by simpa using closed⟩) lo hi M

theorem remaining_prefix {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T row.state R) :
    ∃ p ∈ remaining, Prefix R p := by
  obtain ⟨p,hp,pref⟩ := H3Astra3Thirteen.remaining_prefix lo hi M
  have alive : p ∉ closedPaths := fun dead =>
    closed_leaf dead lo hi (advance (path:=p) M pref)
  exact ⟨p,List.mem_filter.mpr ⟨hp,by simpa using alive⟩,pref⟩

theorem remaining_size : remaining.length = 12 ∧ remaining.Nodup ∧
    remaining.all (fun p => p.length = 6) = true := by decide +kernel

theorem remaining_exact : remaining = [[7,13,47,61,103,6143],
  [7,13,47,61,103,8191],
  [7,13,47,61,127,563],
  [7,13,47,61,127,751],
  [7,13,47,61,127,761],
  [7,13,47,61,127,1523],
  [7,13,47,61,277,383],
  [7,13,47,103,127,191],
  [7,13,47,103,127,277],
  [7,13,61,71,103,277],
  [7,13,61,71,103,283],
  [7,13,61,103,127,191]] := by decide +kernel

#print axioms closed_leaf
#print axioms row_iff_remaining
#print axioms remaining_prefix
#print axioms remaining_size
#print axioms remaining_exact
end Core3139LeafH3.Astra4.Twelve
