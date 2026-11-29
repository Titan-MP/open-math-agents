import AstraLowOddBase

/-! Ordered prefixes of @Titan-MP's fixed-core odd31 row, using
@ubuwaits' integer cutoff and the certified residual support search. -/
namespace Core3139LowFrontier
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover

def oddTails : List (List ℕ) :=
  [[17,61],[17,67],[17,103],[17,127],[43,47],[43,61],[47,61],[61,103]]

def odd31Paths := oddTails.map ([7,11,13] ++ ·)

private def oddBaseStock : Stock := [(3,2),(31,1),(139,2),(11,1),(13,1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem odd31_checked :
    cover Row.odd31.forbidden (numerator Row.odd31.precision) (2^Row.odd31.precision)
      25 2 oddTails oddBaseStock (after Row.odd31.state [7,11,13]) = true := by decide +kernel

theorem odd31_prefix {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator Row.odd31.precision : ℕ):ℚ)/(2^Row.odd31.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false Row.odd31.forbidden T Row.odd31.state R) :
    ∃ path ∈ odd31Paths, Prefix R path := by
  have start := odd_base_prefix lo hi M
  obtain ⟨p,hp,h⟩ := cover_sound (by decide) (by decide) lo hi _ _
    (by decide +kernel) (by decide +kernel) (advance M start) odd31_checked
  exact ⟨[7,11,13]++p,List.mem_map.mpr ⟨p,hp,rfl⟩,prefix_append start h⟩

theorem odd31_of_leaves
    (leaves : ∀ path ∈ odd31Paths, excludes false Row.odd31.forbidden
      Row.odd31.precision (after Row.odd31.state path)) :
    excludes false Row.odd31.forbidden Row.odd31.precision Row.odd31.state := by
  intro T R lo hi M
  obtain ⟨path,hp,h⟩ := odd31_prefix lo hi M
  exact leaves path hp lo hi (advance M h)

end Core3139LowFrontier
