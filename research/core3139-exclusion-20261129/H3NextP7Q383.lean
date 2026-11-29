import H3NextWitness

namespace Core3139LeafH3
open Core3139Prefix Core3139LowFrontier NextWitness
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

private theorem pr3 : Nat.Prime 3 := by norm_num1
private theorem pr61 : Nat.Prime 61 := by norm_num1
private theorem pr103 : Nat.Prime 103 := by norm_num1
private theorem pr127 : Nat.Prime 127 := by norm_num1
private theorem pr139 : Nat.Prime 139 := by norm_num1
private theorem pr383 : Nat.Prime 383 := by norm_num1
private theorem pr487 : Nat.Prime 487 := by norm_num1
private theorem pr617 : Nat.Prime 617 := by norm_num1
private theorem pr761 : Nat.Prime 761 := by norm_num1
private theorem pr823 : Nat.Prime 823 := by norm_num1
private theorem pr1523 : Nat.Prime 1523 := by norm_num1
private theorem pr1531 : Nat.Prime 1531 := by norm_num1
private theorem pr1667 : Nat.Prime 1667 := by norm_num1
private theorem pr1951 : Nat.Prime 1951 := by norm_num1
private theorem pr2297 : Nat.Prime 2297 := by norm_num1
private theorem pr2467 : Nat.Prime 2467 := by norm_num1

private theorem node383_487_617_1531_2467 : Empty ⟨2467,4513429081388833,2305843009213693952,1159951273916930081,false⟩ := by
  apply split _ [(139,2),(127,1),(487,1),(1531,1),(2467,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr487 | exact pr1531 | exact pr2467) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_617_1531 : Empty ⟨1531,1128814650675683,576460752303423488,290105365223650531,false⟩ := by
  apply split _ [(139,2),(127,1),(487,1),(617,1),(1531,1)] [2467] [23,0,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr487 | exact pr617 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 2467 2 617 (by decide) (by decide)]
    exact @node383_487_617_1531_2467

private theorem node383_487_617 : Empty ⟨617,282387989032519,144115188075855872,72573713181357383,false⟩ := by
  apply split _ [(139,2),(127,1),(383,1),(487,1),(617,1)] [1531] [3,23,3,7,3,3,0,5,3,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr383 | exact pr487 | exact pr617) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_487_617_1531

private theorem node383_487_761_823_1531 : Empty ⟨1531,9022320373692011,4611686018427387904,2318736336038846827,false⟩ := by
  apply split _ [(139,2),(487,1),(761,1),(823,1),(1531,1)] [] [23,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr487 | exact pr761 | exact pr823 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_761_823 : Empty ⟨823,2257053365855023,1152921504606846976,580062715024740911,false⟩ := by
  apply split _ [(139,2),(383,1),(487,1),(761,1),(823,1)] [1531] [3,23,5,3,7,3,0,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr383 | exact pr487 | exact pr761 | exact pr823) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_487_761_823_1531

private theorem node383_487_761_1531 : Empty ⟨1531,1129160386986971,576460752303423488,290194219455651547,false⟩ := by
  apply split _ [(139,2),(103,1),(487,1),(761,1),(1531,1)] [] [23,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr487 | exact pr761 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_761 : Empty ⟨761,282474479566303,144115188075855872,72595941248539871,false⟩ := by
  apply split _ [(139,2),(103,1),(383,1),(487,1),(761,1)] [823,1531] [3,23,3,7,3,3,0,0,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr383 | exact pr487 | exact pr761) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @node383_487_761_823
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_487_761_1531

private theorem node383_487_823_1523_1531 : Empty ⟨1531,18056496621725273,9223372036854775808,4640519631783395161,false⟩ := by
  apply split _ [(139,2),(487,1),(823,1),(1523,1),(1531,1)] [] [23,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr487 | exact pr823 | exact pr1523 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_823_1523 : Empty ⟨1523,4517072636264389,2305843009213693952,1160887667519947973,false⟩ := by
  apply split _ [(139,2),(383,1),(487,1),(823,1),(1523,1)] [1531] [23,5,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr383 | exact pr487 | exact pr823 | exact pr1523) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_487_823_1523_1531

private theorem node383_487_823_1531_1667 : Empty ⟨1667,18057520150445381,9223372036854775808,4640782678664462917,false⟩ := by
  apply split _ [(139,1),(127,1),(487,1),(823,1),(1531,1),(1667,1)] [] [23,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr487 | exact pr823 | exact pr1531 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_823_1531 : Empty ⟨1531,4517088124016631,2305843009213693952,1160891647872274167,false⟩ := by
  apply split _ [(3,1),(139,2),(127,1),(487,1),(823,1),(1531,1)] [1667] [23,5,3,3,3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr127 | exact pr487 | exact pr823 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_487_823_1531_1667

private theorem node383_487_823_1667 : Empty ⟨1667,4517328685578433,2305843009213693952,1160953472193657281,false⟩ := by
  apply split _ [(139,1),(127,1),(383,1),(487,1),(823,1),(1667,1)] [] [23,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr383 | exact pr487 | exact pr823 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_823_2297 : Empty ⟨2297,2259035798141999,1152921504606846976,580572200122493743,false⟩ := by
  apply split _ [(139,2),(127,1),(487,1),(823,1),(2297,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr127 | exact pr487 | exact pr823 | exact pr2297) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_823 : Empty ⟨823,1130009635204683,576460752303423488,290412476247603531,false⟩ := by
  apply split _ [(3,1),(139,2),(127,1),(383,1),(487,1),(823,1)] [1523,1531,1667,2297] [3,23,5,7,3,0,5,3,11,3,5,0,0,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr127 | exact pr383 | exact pr487 | exact pr823) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @node383_487_823_1523
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_487_823_1531
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_487_823_1667
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 2297 1 1149 (by decide) (by decide)]
    exact @node383_487_823_2297

private theorem node383_487_1523_1531 : Empty ⟨1531,2259804558976553,1152921504606846976,580769771656974121,false⟩ := by
  apply split _ [(139,2),(103,1),(487,1),(1523,1),(1531,1)] [] [23,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr487 | exact pr1523 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_1523 : Empty ⟨1523,565320147673429,288230376151711744,145287277952071253,false⟩ := by
  apply split _ [(139,2),(103,1),(383,1),(487,1),(1523,1)] [1531] [3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr383 | exact pr487 | exact pr1523) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_487_1523_1531

private theorem node383_487_1531_1667 : Empty ⟨1667,2259932655523541,1152921504606846976,580802692469550037,false⟩ := by
  apply split _ [(139,1),(103,1),(127,1),(487,1),(1531,1),(1667,1)] [] [23,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr487 | exact pr1531 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487_1531 : Empty ⟨1531,565322085994791,288230376151711744,145287776100661287,false⟩ := by
  apply split _ [(3,1),(139,2),(103,1),(127,1),(487,1),(1531,1)] [1667] [23,3,3,3,3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr103 | exact pr127 | exact pr487 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_487_1531_1667

private theorem node383_487_1667 : Empty ⟨1667,565352192727313,288230376151711744,145295513530919441,false⟩ := by
  apply split _ [(139,1),(103,1),(127,1),(383,1),(487,1),(1667,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr383 | exact pr487 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_487 : Empty ⟨487,141422834053563,72057594037927936,36345668351765691,false⟩ := by
  apply split _ [(3,1),(139,2),(103,1),(127,1),(383,1),(487,1)] [617,761,823,1523,1531,1667] [7,3,23,7,3,3,0,3,5,3,0,3,3,11,13,5,0,0,0,5,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr103 | exact pr127 | exact pr383 | exact pr487) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @node383_487_617
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @node383_487_761
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @node383_487_823
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @node383_487_1523
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_487_1531
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_487_1667

private theorem node383_617_1531 : Empty ⟨1531,141391568154449,72057594037927936,36337633015693393,false⟩ := by
  apply split _ [(139,2),(61,1),(127,1),(617,1),(1531,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr127 | exact pr617 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_617 : Empty ⟨617,35370980145757,18014398509481984,9090341897459549,false⟩ := by
  apply split _ [(139,2),(61,1),(127,1),(383,1),(617,1)] [1531] [3,3,3,0,5,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr127 | exact pr383 | exact pr617) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_617_1531

private theorem node383_761_823_1531_1951 : Empty ⟨1951,36144860470376003,18446744073709551616,9289229140886632771,false⟩ := by
  apply split _ [(139,2),(761,1),(823,1),(1531,1),(1951,1)] [] [23,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr761 | exact pr823 | exact pr1531 | exact pr1951) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_761_823_1531 : Empty ⟨1531,1130105837361833,576460752303423488,290437200201991081,false⟩ := by
  apply split _ [(139,2),(61,1),(761,1),(823,1),(1531,1)] [1951] [23,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr761 | exact pr823 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @node383_761_823_1531_1951

private theorem node383_761_823 : Empty ⟨823,282710996544469,144115188075855872,72656726111928533,false⟩ := by
  apply split _ [(139,2),(61,1),(383,1),(761,1),(823,1)] [1531] [3,5,3,0,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr383 | exact pr761 | exact pr823) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_761_823_1531

private theorem node383_761_1531 : Empty ⟨1531,141434873934713,72057594037927936,36348762601221241,false⟩ := by
  apply split _ [(139,2),(61,1),(103,1),(761,1),(1531,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr103 | exact pr761 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_761 : Empty ⟨761,35381813662309,18014398509481984,9093126111213413,false⟩ := by
  apply split _ [(139,2),(61,1),(103,1),(383,1),(761,1)] [823,1531] [3,3,3,0,0,3,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr103 | exact pr383 | exact pr761) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @node383_761_823
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_761_1531

private theorem node383_823_1523_1531 : Empty ⟨1531,2261696702105219,1152921504606846976,581256052441041283,false⟩ := by
  apply split _ [(139,2),(61,1),(823,1),(1523,1),(1531,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr823 | exact pr1523 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_823_1523 : Empty ⟨1523,565793492427367,288230376151711744,145408927553833319,false⟩ := by
  apply split _ [(139,2),(61,1),(383,1),(823,1),(1523,1)] [1531] [5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr383 | exact pr823 | exact pr1523) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_823_1523_1531

private theorem node383_823_1531_1667 : Empty ⟨1667,2261824905907943,1152921504606846976,581289000818341351,false⟩ := by
  apply split _ [(139,1),(61,1),(127,1),(823,1),(1531,1),(1667,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr127 | exact pr823 | exact pr1531 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_823_1531_1951 : Empty ⟨1951,18096178500937263,9223372036854775808,4650717874740876591,false⟩ := by
  apply split _ [(3,1),(139,2),(127,1),(823,1),(1531,1),(1951,1)] [] [23,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr127 | exact pr823 | exact pr1531 | exact pr1951) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_823_1531 : Empty ⟨1531,565795432371693,288230376151711744,145409426119525101,false⟩ := by
  apply split _ [(3,1),(139,2),(61,1),(127,1),(823,1),(1531,1)] [1667,1951] [5,0,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr61 | exact pr127 | exact pr823 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_823_1531_1667
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
    exact @node383_823_1531_1951

private theorem node383_823_1667 : Empty ⟨1667,565825564312699,288230376151711744,145417170028363643,false⟩ := by
  apply split _ [(139,1),(61,1),(127,1),(383,1),(823,1),(1667,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr127 | exact pr383 | exact pr823 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_823 : Empty ⟨823,141541247941449,72057594037927936,36376100720952393,false⟩ := by
  apply split _ [(3,1),(139,2),(61,1),(127,1),(383,1),(823,1)] [1523,1531,1667] [3,5,0,5,3,11,5,0,7,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr61 | exact pr127 | exact pr383 | exact pr823) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @node383_823_1523
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_823_1531
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_823_1667

private theorem node383_1523_1531 : Empty ⟨1531,283055601843059,144115188075855872,72745289673666163,false⟩ := by
  apply split _ [(139,2),(61,1),(103,1),(1523,1),(1531,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr103 | exact pr1523 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_1523 : Empty ⟨1523,70810121166487,36028797018963968,18198201139787159,false⟩ := by
  apply split _ [(139,2),(61,1),(103,1),(383,1),(1523,1)] [1531] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr103 | exact pr383 | exact pr1523) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_1523_1531

private theorem node383_1531_1667 : Empty ⟨1667,283071646790423,144115188075855872,72749413225138711,false⟩ := by
  apply split _ [(139,1),(61,1),(103,1),(127,1),(1531,1),(1667,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr103 | exact pr127 | exact pr1531 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383_1531 : Empty ⟨1531,70810363954173,36028797018963968,18198263536222461,false⟩ := by
  apply split _ [(3,1),(139,2),(61,1),(103,1),(127,1),(1531,1)] [1667] [3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr61 | exact pr103 | exact pr127 | exact pr1531) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_1531_1667

private theorem node383_1667 : Empty ⟨1667,70814135023339,36028797018963968,18199232700998123,false⟩ := by
  apply split _ [(139,1),(61,1),(103,1),(127,1),(383,1),(1667,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr103 | exact pr127 | exact pr383 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node383 : Empty ⟨383,17714153752089,9007199254740992,4552537514286873,false⟩ := by
  apply split _ [(3,1),(139,2),(61,1),(103,1),(127,1),(383,1)] [487,617,761,823,1523,1531,1667] [7,3,3,0,3,5,3,0,3,0,3,3,11,13,5,0,0,0,5,17,7,7,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr61 | exact pr103 | exact pr127 | exact pr383) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 487 3 61 (by decide) (by decide)]
    exact @node383_487
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 617 1 309 (by decide) (by decide)]
    exact @node383_617
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 761 1 381 (by decide) (by decide)]
    exact @node383_761
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 823 3 103 (by decide) (by decide)]
    exact @node383_823
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1523 2 381 (by decide) (by decide)]
    exact @node383_1523
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1531 2 383 (by decide) (by decide)]
    exact @node383_1531
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node383_1667
theorem exclude7_383 : Empty (after row.state [7,13,61,103,127,383]) := by
  have eq : after row.state [7,13,61,103,127,383] = ⟨383,17714153752089,9007199254740992,4552537514286873,false⟩ := by decide +kernel
  rw [eq]
  exact @node383

#print axioms exclude7_383
end Core3139LeafH3
