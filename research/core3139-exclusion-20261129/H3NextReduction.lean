import H3NextP7Q383
import H3NextP3Q487
import H3NextP3Q311
import H3NextP0Q4943
import LeafH3Node0
import LeafH3Node1
import LeafH3Node2
import LeafH3Node3
import LeafH3Node4
import LeafH3Node5
import LeafH3Node6
import LeafH3Node7
import LeafH3ReductionBase
import LeafH3Cut4Q281
import LeafH3Cut6Q0
/-! Exact six-prime reduction of the fixed-core height-three row, including a
closed five-prime prefix and separately checked sixth-prime exclusions.
The row and interval search follow @Titan-MP and @ubuwaits, with the residual
capacity proof due to @jakubkrcmar. -/
namespace Core3139LeafH3.Reduced
open Core3139Prefix Core3139LowSeed Core3139LowFrontier Core3139ExponentCover Core3139SmallRows
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option Elab.async false

def frontier : List (List ℕ) :=
  [[7,13,47,61,103,6143],
   [7,13,47,61,103,8191],
   [7,13,47,61,103,9887],
   [7,13,47,61,103,11467],
   [7,13,47,61,103,13183],
   [7,13,47,61,103,17791],
   [7,13,47,61,127,563],
   [7,13,47,61,127,751],
   [7,13,47,61,127,761],
   [7,13,47,61,127,1523],
   [7,13,47,61,127,1663],
   [7,13,47,61,127,1667],
   [7,13,47,61,127,1951],
   [7,13,47,61,191,277],
   [7,13,47,61,191,487],
   [7,13,47,61,277,281],
   [7,13,47,61,277,383],
   [7,13,47,103,127,191],
   [7,13,47,103,127,277],
   [7,13,47,103,127,383],
   [7,13,61,71,103,277],
   [7,13,61,71,103,283],
   [7,13,61,103,127,191],
   [7,13,61,103,127,277]]


abbrev Empty (s : State) := excludes false row.forbidden row.precision s

private theorem collect0 (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty (after row.state prefix0) := by
  apply small_cover (p:=prefix0) (qs:=next0) (@next0_forced)
  intro q h
  simp only [next0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @exclude0_4943
  · exact @rest [7, 13, 47, 61, 103, 6143] (by decide)
  · exact @rest [7, 13, 47, 61, 103, 8191] (by decide)
  · exact @rest [7, 13, 47, 61, 103, 9887] (by decide)
  · exact @rest [7, 13, 47, 61, 103, 11467] (by decide)
  · exact @rest [7, 13, 47, 61, 103, 13183] (by decide)
  · exact @rest [7, 13, 47, 61, 103, 17791] (by decide)


private theorem collect1 (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty (after row.state prefix1) := by
  apply small_cover (p:=prefix1) (qs:=next1) (@next1_forced)
  intro q h
  simp only [next1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @rest [7, 13, 47, 61, 127, 563] (by decide)
  · exact @rest [7, 13, 47, 61, 127, 751] (by decide)
  · exact @rest [7, 13, 47, 61, 127, 761] (by decide)
  · exact @rest [7, 13, 47, 61, 127, 1523] (by decide)
  · exact @rest [7, 13, 47, 61, 127, 1663] (by decide)
  · exact @rest [7, 13, 47, 61, 127, 1667] (by decide)
  · exact @rest [7, 13, 47, 61, 127, 1951] (by decide)


private theorem collect2 (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty (after row.state prefix2) := by
  apply small_cover (p:=prefix2) (qs:=next2) (@next2_forced)
  intro q h
  simp only [next2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact @rest [7, 13, 47, 61, 191, 277] (by decide)
  · exact @rest [7, 13, 47, 61, 191, 487] (by decide)


private theorem collect3 (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty (after row.state prefix3) := by
  apply small_cover (p:=prefix3) (qs:=next3) (@next3_forced)
  intro q h
  simp only [next3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact @rest [7, 13, 47, 61, 277, 281] (by decide)
  · exact @exclude3_311
  · exact @rest [7, 13, 47, 61, 277, 383] (by decide)
  · exact @exclude3_487


private theorem collect4 (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty (after row.state prefix4) := by
  apply small_cover (p:=prefix4) (qs:=next4) (@next4_forced)
  intro q h
  simp only [next4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact @rest [7, 13, 47, 103, 127, 191] (by decide)
  · exact @rest [7, 13, 47, 103, 127, 277] (by decide)
  · exact @cut4_281
  · exact @rest [7, 13, 47, 103, 127, 383] (by decide)


private theorem collect5 (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty (after row.state prefix5) := by
  apply small_cover (p:=prefix5) (qs:=next5) (@next5_forced)
  intro q h
  simp only [next5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact @rest [7, 13, 61, 71, 103, 277] (by decide)
  · exact @rest [7, 13, 61, 71, 103, 283] (by decide)


private theorem collect7 (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty (after row.state prefix7) := by
  apply small_cover (p:=prefix7) (qs:=next7) (@next7_forced)
  intro q h
  simp only [next7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact @rest [7, 13, 61, 103, 127, 191] (by decide)
  · exact @rest [7, 13, 61, 103, 127, 277] (by decide)
  · exact @exclude7_383


theorem row_of_frontier (rest : ∀ p∈frontier, Empty (after row.state p)) : Empty row.state := by
  apply height3with31_of_leaves
  intro p hp
  simp only [height3with31Paths,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @collect0 rest
  · exact @collect1 rest
  · exact @collect2 rest
  · exact @collect3 rest
  · exact @collect4 rest
  · exact @collect5 rest
  · exact @cut6_0
  · exact @collect7 rest

theorem frontier_size : frontier.length = 24 ∧ frontier.Nodup ∧
    frontier.all (fun p => p.length=6) = true := by decide

#print axioms row_of_frontier
#print axioms frontier_size
end Core3139LeafH3.Reduced
