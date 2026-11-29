import H3Astra2Frontier
import H3Astra2P2Q277
import H3Astra3P2Q487
import H3Astra3P3Q281

namespace Core3139LeafH3.H3Astra3Thirteen
open Core3139Prefix Core3139LowSeed Core3139LowFrontier Core3139ExponentCover Core3139SmallRows
open Reduced

def closedPaths : List (List ℕ) := [[7,13,47,61,191,277],
  [7,13,47,61,191,487],
  [7,13,47,61,277,281]]

def remaining : List (List ℕ) := TableFrontier.remaining.filter (fun p => p ∉ closedPaths)

theorem closed_leaf {p : List ℕ} (hp : p ∈ closedPaths) : Empty (after row.state p) := by
  simp only [closedPaths,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact @exclude2_277
  · exact @exclude2_487
  · exact @exclude3_281

theorem row_iff_remaining : Empty row.state ↔ ∀ p ∈ remaining, Empty (after row.state p) := by
  rw [TableFrontier.row_iff_remaining]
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
  obtain ⟨p,hp,pref⟩ := TableFrontier.remaining_prefix lo hi M
  have alive : p ∉ closedPaths := fun dead =>
    closed_leaf dead lo hi (advance (path:=p) M pref)
  exact ⟨p,List.mem_filter.mpr ⟨hp,by simpa using alive⟩,pref⟩

theorem remaining_size : remaining.length = 13 ∧ remaining.Nodup ∧
    remaining.all (fun p => p.length = 6) = true := by decide +kernel

theorem remaining_exact : remaining = [[7,13,47,61,103,6143],
  [7,13,47,61,103,8191],
  [7,13,47,61,103,13183],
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

theorem excludePrefix191 : Empty (after row.state [7,13,47,61,191]) := by
  apply small_cover (p:=prefix2) (qs:=next2) (@next2_forced)
  intro q h
  simp only [next2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact @exclude2_277
  · exact @exclude2_487

#print axioms excludePrefix191
#print axioms closed_leaf
#print axioms row_iff_remaining
#print axioms remaining_prefix
#print axioms remaining_size
#print axioms remaining_exact
end Core3139LeafH3.H3Astra3Thirteen
