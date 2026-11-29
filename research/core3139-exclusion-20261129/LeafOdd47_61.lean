import LeafOddSplit
namespace Core3139LeafOdd
open Core3139Prefix Core3139Candidates Core3139Search Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover Core3139LowFrontier

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem excluded47_61_103_127_131_277_487_523_751_823_4447 : Excluded (take (take (take (take (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) 523) 751) 823) 4447) := by
  apply of_coarse [(127,1),(277,1),(487,1),(523,1),(751,1),(823,1),(4447,1)] 7 <;> decide +kernel

theorem next47_61_103_127_131_277_487_523_751_823 : Next (take (take (take (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) 523) 751) 823) {4447} := by
  apply of_branches _ [(139,1),(127,1),(277,1),(487,1),(523,1),(751,1),(823,1)] 6 <;> decide +kernel

theorem excluded47_61_103_127_131_277_487_523_751_823 : Excluded (take (take (take (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) 523) 751) 823) := by
  apply excluded_split next47_61_103_127_131_277_487_523_751_823
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_103_127_131_277_487_523_751_823_4447

theorem next47_61_103_127_131_277_487_523_751 : Next (take (take (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) 523) 751) {823} := by
  apply of_branches _ [(139,1),(103,1),(127,1),(277,1),(487,1),(523,1),(751,1)] 2 <;> decide +kernel

theorem excluded47_61_103_127_131_277_487_523_751 : Excluded (take (take (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) 523) 751) := by
  apply excluded_split next47_61_103_127_131_277_487_523_751
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_103_127_131_277_487_523_751_823

theorem next47_61_103_127_131_277_487_523 : Next (take (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) 523) {751} := by
  apply of_branches _ [(139,1),(47,1),(103,1),(127,1),(277,1),(487,1),(523,1)] 2 <;> decide +kernel

theorem excluded47_61_103_127_131_277_487_523 : Excluded (take (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) 523) := by
  apply excluded_split next47_61_103_127_131_277_487_523
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_103_127_131_277_487_523_751

theorem next47_61_103_127_131_277_487 : Next (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) {523} := by
  apply of_branches _ [(139,1),(47,1),(103,1),(127,1),(131,1),(277,1),(487,1)] 3 <;> decide +kernel

theorem excluded47_61_103_127_131_277_487 : Excluded (take (take (take (take (take (state 47 61) 103) 127) 131) 277) 487) := by
  apply excluded_split next47_61_103_127_131_277_487
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_103_127_131_277_487_523

theorem next47_61_103_127_131_277 : Next (take (take (take (take (state 47 61) 103) 127) 131) 277) {487} := by
  apply of_branches _ [(139,1),(47,1),(61,1),(103,1),(127,1),(131,1),(277,1)] 6 <;> decide +kernel

theorem excluded47_61_103_127_131_277 : Excluded (take (take (take (take (state 47 61) 103) 127) 131) 277) := by
  apply excluded_split next47_61_103_127_131_277
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_103_127_131_277_487

theorem next47_61_103_127_131 : Next (take (take (take (state 47 61) 103) 127) 131) {277} := by
  apply of_branches _ [(139,2),(47,1),(61,1),(103,1),(127,1),(131,1)] 4 <;> decide +kernel

theorem excluded47_61_103_127_131 : Excluded (take (take (take (state 47 61) 103) 127) 131) := by
  apply excluded_split next47_61_103_127_131
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_103_127_131_277

theorem excluded47_61_103_127_277 : Excluded (take (take (take (state 47 61) 103) 127) 277) := by
  apply of_coarse [(3,1),(139,1),(11,1),(47,1),(61,1),(103,1),(127,1),(277,1)] 6 <;> decide +kernel

theorem next47_61_103_127 : Next (take (take (state 47 61) 103) 127) {131,277} := by
  apply of_branches _ [(3,1),(139,2),(11,1),(47,1),(61,1),(103,1),(127,1)] 6 <;> decide +kernel

theorem excluded47_61_103_127 : Excluded (take (take (state 47 61) 103) 127) := by
  apply excluded_split next47_61_103_127
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact excluded47_61_103_127_131
  · exact excluded47_61_103_127_277

theorem next47_61_103 : Next (take (state 47 61) 103) {127} := by
  apply of_branches _ [(3,1),(139,2),(11,1),(47,1),(61,1),(103,1)] 6 <;> decide +kernel

theorem excluded47_61_103 : Excluded (take (state 47 61) 103) := by
  apply excluded_split next47_61_103
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_103_127

theorem excluded47_61_127_277 : Excluded (take (take (state 47 61) 127) 277) := by
  apply of_coarse [(3,1),(139,1),(11,1),(13,1),(47,1),(61,1),(127,1),(277,1)] 5 <;> decide +kernel

theorem next47_61_127 : Next (take (state 47 61) 127) {277} := by
  apply of_branches _ [(3,1),(139,2),(11,1),(13,1),(47,1),(61,1),(127,1)] 5 <;> decide +kernel

theorem excluded47_61_127 : Excluded (take (state 47 61) 127) := by
  apply excluded_split next47_61_127
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  subst q
  exact excluded47_61_127_277

theorem next47_61 : Next (state 47 61) {103,127} := by
  apply of_branches _ [(3,1),(139,2),(11,1),(13,1),(47,1),(61,1)] 4 <;> decide +kernel

theorem excluded47_61 : Excluded (state 47 61) := by
  apply excluded_split next47_61
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact excluded47_61_103
  · exact excluded47_61_127

#print axioms excluded47_61
end Core3139LeafOdd
