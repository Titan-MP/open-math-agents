import H3NextWitness

namespace Core3139LeafH3
open Core3139Prefix Core3139LowFrontier NextWitness
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

private theorem pr47 : Nat.Prime 47 := by norm_num1
private theorem pr61 : Nat.Prime 61 := by norm_num1
private theorem pr139 : Nat.Prime 139 := by norm_num1
private theorem pr4943 : Nat.Prime 4943 := by norm_num1
private theorem pr499711 : Nat.Prime 499711 := by norm_num1
private theorem pr524287 : Nat.Prime 524287 := by norm_num1
private theorem pr618271 : Nat.Prime 618271 := by norm_num1
private theorem pr770047 : Nat.Prime 770047 := by norm_num1
private theorem pr1236541 : Nat.Prime 1236541 := by norm_num1
private theorem pr4554751 : Nat.Prime 4554751 := by norm_num1
private theorem pr6689791 : Nat.Prime 6689791 := by norm_num1
private theorem pr7995391 : Nat.Prime 7995391 := by norm_num1
private theorem pr13379581 : Nat.Prime 13379581 := by norm_num1
private theorem pr14529391 : Nat.Prime 14529391 := by norm_num1
private theorem pr15990781 : Nat.Prime 15990781 := by norm_num1
private theorem pr16777183 : Nat.Prime 16777183 := by norm_num1
private theorem pr26759167 : Nat.Prime 26759167 := by norm_num1
private theorem pr29737087 : Nat.Prime 29737087 := by norm_num1
private theorem pr31981567 : Nat.Prime 31981567 := by norm_num1

private theorem node4943_499711_4554751_6689791_13379581 : Empty ⟨13379581,150527785661935413804563,77371252455336267181195264,38685640915117401347772691,false⟩ := by
  apply split _ [(4943,1),(499711,1),(4554751,1),(13379581,1)] [] [3,11,3,7,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr499711 | exact pr4554751 | exact pr13379581) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_499711_4554751_6689791 : Empty ⟨6689791,75263898456247962761393,38685626227668133590597632,19342821903255726429678001,false⟩ := by
  apply split _ [(4943,1),(499711,1),(4554751,1),(6689791,1)] [13379581] [47,3,0,17,3,3,7,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr499711 | exact pr4554751 | exact pr6689791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 13379581 1 6689791 (by decide) (by decide)]
    exact @node4943_499711_4554751_6689791_13379581

private theorem node4943_499711_4554751 : Empty ⟨4554751,73499911823055150859,37778931862957161709568,18889477338525173770763,false⟩ := by
  apply split _ [(139,1),(47,1),(4943,1),(499711,1),(4554751,1)] [6689791] [47,3,17,3,3,7,17,3,7,3,17,13,3,3,193,3,223,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr499711 | exact pr4554751) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6689791 10 6533 (by decide) (by decide)]
    exact @node4943_499711_4554751_6689791

private theorem node4943_499711_6689791_13379581 : Empty ⟨13379581,4593744467482201007,2361183241434822606848,1180592328142925658799,false⟩ := by
  apply split _ [(139,1),(4943,1),(499711,1),(13379581,1)] [] [3,7,193] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr499711 | exact pr13379581) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_499711_6689791 : Empty ⟨6689791,2296872405411067877,1180591620717411303424,590296208190644444389,false⟩ := by
  apply split _ [(139,1),(4943,1),(499711,1),(6689791,1)] [13379581] [47,3,0,3,7,3,3,223] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr499711 | exact pr6689791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 13379581 1 6689791 (by decide) (by decide)]
    exact @node4943_499711_6689791_13379581

private theorem node4943_499711_14529391 : Empty ⟨14529391,35888634229162943,18446744073709551616,9223378996894876351,false⟩ := by
  apply split _ [(4943,1),(499711,1),(14529391,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact pr4943 | exact pr499711 | exact pr14529391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_499711 : Empty ⟨499711,2243039793702151,1152921504606846976,576461226981452807,false⟩ := by
  apply split _ [(139,2),(47,1),(4943,1),(499711,1)] [4554751,6689791,14529391] [7,3,47,3,3,317,3,7,11,3,17,3,3,31,3,17,71,3,13,3,3,0,3,3,311,3,223,7,3,0,3,3,31,3,7,3,199,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr499711) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4554751 15 139 (by decide) (by decide)]
    exact @node4943_499711_4554751
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6689791 10 6533 (by decide) (by decide)]
    exact @node4943_499711_6689791
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 14529391 4 908087 (by decide) (by decide)]
    exact @node4943_499711_14529391

private theorem node4943_524287_4554751_6689791_7995391_13379581_15990781_16777183 : Empty ⟨16777183,80813977172101667697038248238759,41538374868278621028243970633760768,20769192133230128598138829797361063,false⟩ := by
  apply split _ [(4943,1),(4554751,1),(13379581,1),(15990781,1),(16777183,1)] [] [3,31,5,467,11,3,3,29,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr4554751 | exact pr13379581 | exact pr15990781 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_6689791_7995391_13379581_15990781 : Empty ⟨15990781,2525436937156235766867244164551,1298074214633706907132624082305024,649037292849152592084881750289607,false⟩ := by
  apply split _ [(4943,1),(524287,1),(4554751,1),(13379581,1),(15990781,1)] [16777183] [3,31,467,11,3,29,0,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr13379581 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391_13379581_15990781_16777183

private theorem node4943_524287_4554751_6689791_7995391_13379581_16777183 : Empty ⟨16777183,40406991112943584493458470641549,20769187434139310514121985316880384,10384596716026501214818826954878093,false⟩ := by
  apply split _ [(4943,1),(4554751,1),(7995391,1),(13379581,1),(16777183,1)] [] [3,31,5,11,3,3,29,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr4554751 | exact pr7995391 | exact pr13379581 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_6689791_7995391_13379581 : Empty ⟨13379581,1262718547543521047801759162861,649037107316853453566312041152512,324518666718684909285052104855277,false⟩ := by
  apply split _ [(4943,1),(524287,1),(4554751,1),(7995391,1),(13379581,1)] [15990781,16777183] [3,31,11,0,3,3,29,0,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr7995391 | exact pr13379581) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391_13379581_15990781
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391_13379581_16777183

private theorem node4943_524287_4554751_6689791_7995391_15990781_16777183 : Empty ⟨16777183,40406991606099711765610387927949,20769187434139310514121985316880384,10384596842767625923761869697482893,false⟩ := by
  apply split _ [(4943,1),(4554751,1),(6689791,1),(15990781,1),(16777183,1)] [] [3,31,5,467,3,3,29,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr4554751 | exact pr6689791 | exact pr15990781 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_6689791_7995391_15990781 : Empty ⟨15990781,1262718562954650943633181652461,649037107316853453566312041152512,324518670679345292513727684682477,false⟩ := by
  apply split _ [(4943,1),(524287,1),(4554751,1),(6689791,1),(15990781,1)] [16777183] [3,31,467,3,3,29,0,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr6689791 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391_15990781_16777183

private theorem node4943_524287_4554751_6689791_7995391_16777183 : Empty ⟨16777183,20203497066496325636212227854639,10384593717069655257060992658440192,5192298746089555688506542558642223,false⟩ := by
  apply split _ [(4943,1),(4554751,1),(6689791,1),(7995391,1),(16777183,1)] [] [3,31,5,3,3,3,29,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr4554751 | exact pr6689791 | exact pr7995391 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_6689791_7995391 : Empty ⟨7995391,631359320960030004967627777871,324518553658426726783156020576256,162259345486727711276680338912847,false⟩ := by
  apply split _ [(4943,1),(524287,1),(4554751,1),(6689791,1),(7995391,1)] [13379581,15990781,16777183] [47,3,0,3,0,3,17,3,3,0,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr6689791 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 13379581 1 6689791 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391_13379581
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391_15990781
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391_16777183

private theorem node4943_524287_4554751_6689791_13379581_16777183_31981567 : Empty ⟨31981567,161627979613130841843469961699213,83076749736557242056487941267521536,41538390760574626353771780156697741,false⟩ := by
  apply split _ [(4943,1),(4554751,1),(13379581,1),(16777183,1),(31981567,1)] [] [31,5,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr4554751 | exact pr13379581 | exact pr16777183 | exact pr31981567) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_6689791_13379581_16777183 : Empty ⟨16777183,308280915578682600275704679,158456325028528675187087900672,79228195303721428270856102503,false⟩ := by
  apply split _ [(61,1),(4943,1),(4554751,1),(13379581,1),(16777183,1)] [31981567] [3,31,5,11,3,7,0,97] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr61 | exact pr4943 | exact pr4554751 | exact pr13379581 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 31981567 19 61 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_13379581_16777183_31981567

private theorem node4943_524287_4554751_6689791_13379581 : Empty ⟨13379581,9633779186052912723831431,4951760157141521099596496896,2475881250815598570024677767,false⟩ := by
  apply split _ [(61,1),(4943,1),(524287,1),(4554751,1),(13379581,1)] [16777183] [3,11,3,0,7,3,97] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr61 | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr13379581) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_13379581_16777183

private theorem node4943_524287_4554751_6689791_16777183 : Empty ⟨16777183,154140469309915658134661069,79228162514264337593543950336,39614100612648324140607894733,false⟩ := by
  apply split _ [(61,1),(4943,1),(4554751,1),(6689791,1),(16777183,1)] [] [3,3,3,7,97] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr61 | exact pr4943 | exact pr4554751 | exact pr6689791 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_6689791 : Empty ⟨6689791,4816889953044426508100141,2475880078570760549798248448,1237940717932417612581736237,false⟩ := by
  apply split _ [(61,1),(4943,1),(524287,1),(4554751,1),(6689791,1)] [7995391,13379581,16777183] [47,3,0,17,3,3,0,3,7,0,3,3,97] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr61 | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr6689791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_7995391
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 13379581 1 6689791 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_13379581
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791_16777183

private theorem node4943_524287_4554751_7995391_15990781_16777183_26759167 : Empty ⟨26759167,161627984544692114564989134563213,83076749736557242056487941267521536,41538392027985873443202207582745741,false⟩ := by
  apply split _ [(4943,1),(4554751,1),(15990781,1),(16777183,1),(26759167,1)] [] [31,5,467] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr4554751 | exact pr15990781 | exact pr16777183 | exact pr26759167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_7995391_15990781_16777183_29737087 : Empty ⟨29737087,5050874535923664218545554593089,2596148429267413814265248164610048,1298074755732381704166207530423873,false⟩ := by
  apply split _ [(139,1),(4554751,1),(15990781,1),(16777183,1),(29737087,1)] [] [31,5,467] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4554751 | exact pr15990781 | exact pr16777183 | exact pr29737087) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_7995391_15990781_16777183 : Empty ⟨16777183,39459958638864714452922769087,20282409603651670423947251286016,10141209370188231614401151655359,false⟩ := by
  apply split _ [(139,1),(47,1),(4943,1),(4554751,1),(15990781,1),(16777183,1)] [26759167,29737087] [3,31,5,467,3,7,3,0,193,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr4554751 | exact pr15990781 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 26759167 12 6533 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_15990781_16777183_26759167
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 29737087 7 232321 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_15990781_16777183_29737087

private theorem node4943_524287_4554751_7995391_15990781_26759167 : Empty ⟨26759167,5050874818077802135730084030957,2596148429267413814265248164610048,1298074828245995148882631595955949,false⟩ := by
  apply split _ [(4943,1),(524287,1),(4554751,1),(15990781,1),(26759167,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr15990781 | exact pr26759167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_7995391_15990781_29737087 : Empty ⟨29737087,157839838655619965649095749921,81129638414606681695789005144064,40564838534494331171817607729697,false⟩ := by
  apply split _ [(139,1),(524287,1),(4554751,1),(15990781,1),(29737087,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr524287 | exact pr4554751 | exact pr15990781 | exact pr29737087) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_7995391_15990781 : Empty ⟨15990781,1233123780964567445344043743,633825300114114700748351602688,316912811707893833453419241951,false⟩ := by
  apply split _ [(139,1),(47,1),(4943,1),(524287,1),(4554751,1),(15990781,1)] [16777183,26759167,29737087] [3,3,0,7,3,0,193,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_15990781_16777183
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 26759167 12 6533 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_15990781_26759167
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 29737087 7 232321 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_15990781_29737087

private theorem node4943_524287_4554751_7995391_16777183_26759167 : Empty ⟨26759167,80813997326132502881746866621743,41538374868278621028243970633760768,20769197312816053240608944721787951,false⟩ := by
  apply split _ [(4943,1),(4554751,1),(7995391,1),(16777183,1),(26759167,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr4554751 | exact pr7995391 | exact pr16777183 | exact pr26759167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_7995391_16777183_29737087 : Empty ⟨29737087,2525437425892659125278568963179,1298074214633706907132624082305024,649037418454413395196592223537003,false⟩ := by
  apply split _ [(139,1),(4554751,1),(7995391,1),(16777183,1),(29737087,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4554751 | exact pr7995391 | exact pr16777183 | exact pr29737087) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_7995391_16777183 : Empty ⟨16777183,19729980553266984780447473557,10141204801825835211973625643008,5070605002189615088575000704149,false⟩ := by
  apply split _ [(139,1),(47,1),(4943,1),(4554751,1),(7995391,1),(16777183,1)] [26759167,29737087] [3,3,7,3,0,193,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr4554751 | exact pr7995391 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 26759167 12 6533 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_16777183_26759167
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 29737087 7 232321 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_16777183_29737087

private theorem node4943_524287_4554751_7995391_26759167 : Empty ⟨26759167,2525437566969736906271000290127,1298074214633706907132624082305024,649037454711222384911647074562639,false⟩ := by
  apply split _ [(4943,1),(524287,1),(4554751,1),(7995391,1),(26759167,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr7995391 | exact pr26759167) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751_7995391 : Empty ⟨7995391,616561929039618131934691573,316912650057057350374175801344,158456415763181859907215734261,false⟩ := by
  apply split _ [(139,1),(47,1),(4943,1),(524287,1),(4554751,1),(7995391,1)] [15990781,16777183,26759167] [47,3,0,17,3,3,0,3,7,17,3,3,3,193,223,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr524287 | exact pr4554751 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_15990781
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_16777183
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 26759167 12 6533 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391_26759167

private theorem node4943_524287_4554751_16777183 : Empty ⟨16777183,150527824561586302859647,77371252455336267181195264,38685650912327679834929279,false⟩ := by
  apply split _ [(139,1),(47,1),(61,1),(4943,1),(4554751,1),(16777183,1)] [] [3,3,7,97,3,3,193,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr61 | exact pr4943 | exact pr4554751 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_4554751 : Empty ⟨4554751,4703994797930045703583,2417851639229258349412352,1208926663068021745820831,false⟩ := by
  apply split _ [(139,1),(47,1),(61,1),(4943,1),(524287,1),(4554751,1)] [6689791,7995391,16777183] [47,3,17,3,3,0,17,3,7,0,3,1061,3,97,3,17,13,3,3,29,3,193,3,223,3,3,7,0,3,17,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr61 | exact pr4943 | exact pr524287 | exact pr4554751) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6689791 10 6533 (by decide) (by decide)]
    exact @node4943_524287_4554751_6689791
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_524287_4554751_7995391
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_4554751_16777183

private theorem node4943_524287_6689791_7995391_13379581_15990781_16777183 : Empty ⟨16777183,2466247403408469927310695251,1267650600228229401496703205376,633825582675976771318848679507,false⟩ := by
  apply split _ [(139,1),(4943,1),(13379581,1),(15990781,1),(16777183,1)] [] [3,11,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr13379581 | exact pr15990781 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_6689791_7995391_13379581_15990781 : Empty ⟨15990781,77070235950267483687812339,39614081257132168796771975168,19807050639218743307767771123,false⟩ := by
  apply split _ [(139,1),(4943,1),(524287,1),(13379581,1),(15990781,1)] [16777183] [3,11,0,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr524287 | exact pr13379581 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391_13379581_15990781_16777183

private theorem node4943_524287_6689791_7995391_13379581_16777183 : Empty ⟨16777183,1233123778818898825553960561,633825300114114700748351602688,316912811156456998167367864177,false⟩ := by
  apply split _ [(139,1),(4943,1),(7995391,1),(13379581,1),(16777183,1)] [] [3,11,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr7995391 | exact pr13379581 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_6689791_7995391_13379581 : Empty ⟨13379581,38535120384967131165774929,19807040628566084398385987584,9903525938936552709604156753,false⟩ := by
  apply split _ [(139,1),(4943,1),(524287,1),(7995391,1),(13379581,1)] [15990781,16777183] [3,0,0,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr524287 | exact pr7995391 | exact pr13379581) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391_13379581_15990781
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391_13379581_16777183

private theorem node4943_524287_6689791_7995391_15990781_16777183 : Empty ⟨16777183,1233123793868832771631170161,633825300114114700748351602688,316912815024290022309210731377,false⟩ := by
  apply split _ [(139,1),(4943,1),(6689791,1),(15990781,1),(16777183,1)] [] [3,3,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr6689791 | exact pr15990781 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_6689791_7995391_15990781 : Empty ⟨15990781,38535120855277595013429329,19807040628566084398385987584,9903526059806341918451337553,false⟩ := by
  apply split _ [(139,1),(4943,1),(524287,1),(6689791,1),(15990781,1)] [16777183] [3,0,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr524287 | exact pr6689791 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391_15990781_16777183

private theorem node4943_524287_6689791_7995391_16777183 : Empty ⟨16777183,616561935491751198569032571,316912650057057350374175801344,158456417421380058032241370747,false⟩ := by
  apply split _ [(139,1),(4943,1),(6689791,1),(7995391,1),(16777183,1)] [] [3,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr6689791 | exact pr7995391 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_6689791_7995391 : Empty ⟨7995391,19267561632555582224033819,9903520314283042199192993792,4951763339566784631576691483,false⟩ := by
  apply split _ [(139,1),(4943,1),(524287,1),(6689791,1),(7995391,1)] [13379581,15990781,16777183] [47,3,0,0,3,0,3,7,3,193,223] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr524287 | exact pr6689791 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 13379581 1 6689791 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391_13379581
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391_15990781
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391_16777183

private theorem node4943_524287_6689791_13379581_16777183 : Empty ⟨16777183,9407988991151630778131,4835703278458516698824704,2417853170725969109979667,false⟩ := by
  apply split _ [(139,1),(61,1),(4943,1),(13379581,1),(16777183,1)] [] [3,7,97,193,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr4943 | exact pr13379581 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_6689791_13379581 : Empty ⟨13379581,293999673497267988659,151115727451828646838272,75557916088797873085363,false⟩ := by
  apply split _ [(139,1),(61,1),(4943,1),(524287,1),(13379581,1)] [16777183] [3,0,3,97,193,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr4943 | exact pr524287 | exact pr13379581) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_6689791_13379581_16777183

private theorem node4943_524287_6689791_16777183 : Empty ⟨16777183,4703994847155920593841,2417851639229258349412352,1208926675719071592617137,false⟩ := by
  apply split _ [(139,1),(61,1),(4943,1),(6689791,1),(16777183,1)] [] [3,97,193,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr4943 | exact pr6689791 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_6689791 : Empty ⟨6689791,146999847735512936849,75557863725914323419136,37778960868026824770193,false⟩ := by
  apply split _ [(139,1),(61,1),(4943,1),(524287,1),(6689791,1)] [7995391,13379581,16777183] [47,3,0,3,0,3,0,3,3,3,193,223,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr4943 | exact pr524287 | exact pr6689791) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_524287_6689791_7995391
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 13379581 1 6689791 (by decide) (by decide)]
    exact @node4943_524287_6689791_13379581
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_6689791_16777183

private theorem node4943_524287_7995391_14529391_15990781_16777183 : Empty ⟨16777183,19267560833234872577912099,9903520314283042199192993792,4951763134141362252523409443,false⟩ := by
  apply split _ [(4943,1),(14529391,1),(15990781,1),(16777183,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr14529391 | exact pr15990781 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_7995391_14529391_15990781 : Empty ⟨15990781,602111311927289082991811,309485009821345068724781056,154742607165313294328895427,false⟩ := by
  apply split _ [(4943,1),(524287,1),(14529391,1),(15990781,1)] [16777183] [3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr14529391 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_7995391_14529391_15990781_16777183

private theorem node4943_524287_7995391_14529391 : Empty ⟨14529391,301055674790470821190721,154742504910672534362390528,77371308421151001046015297,false⟩ := by
  apply split _ [(4943,1),(524287,1),(7995391,1),(14529391,1)] [15990781] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr4943 | exact pr524287 | exact pr7995391 | exact pr14529391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_524287_7995391_14529391_15990781

private theorem node4943_524287_7995391_15990781_16777183 : Empty ⟨16777183,1204222634959012097248843,618970019642690137449562112,309485217184466108992952651,false⟩ := by
  apply split _ [(139,2),(47,1),(4943,1),(15990781,1),(16777183,1)] [] [3,7,193,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr15990781 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_7995391_15990781 : Empty ⟨15990781,37631959585512989602027,19342813113834066795298816,9671413613476838327720939,false⟩ := by
  apply split _ [(139,2),(47,1),(4943,1),(524287,1),(15990781,1)] [16777183] [3,0,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr524287 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_7995391_15990781_16777183

private theorem node4943_524287_7995391_16777183 : Empty ⟨16777183,602111355133158955227673,309485009821345068724781056,154742618269221851493511961,false⟩ := by
  apply split _ [(139,2),(47,1),(4943,1),(7995391,1),(16777183,1)] [] [3,7,193,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr7995391 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_7995391 : Empty ⟨7995391,18815980969433218267897,9671406556917033397649408,4835707109144337094849529,false⟩ := by
  apply split _ [(139,2),(47,1),(4943,1),(524287,1),(7995391,1)] [14529391,15990781,16777183] [47,3,0,3,0,3,17,3,3,193,223,3,7,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr4943 | exact pr524287 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 14529391 4 908087 (by decide) (by decide)]
    exact @node4943_524287_7995391_14529391
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_524287_7995391_15990781
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_7995391_16777183

private theorem node4943_524287_14529391 : Empty ⟨14529391,2296872806122767491,1180591620717411303424,590296311173551245187,false⟩ := by
  apply split _ [(61,1),(4943,1),(524287,1),(14529391,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr61 | exact pr4943 | exact pr524287 | exact pr14529391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287_16777183 : Empty ⟨16777183,4593745654605596683,2361183241434822606848,1180592633233638347531,false⟩ := by
  apply split _ [(139,2),(47,1),(61,1),(4943,1),(16777183,1)] [] [3,193,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr61 | exact pr4943 | exact pr16777183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_524287 : Empty ⟨524287,143554560262959787,73786976294838206464,36893521987580665259,false⟩ := by
  apply split _ [(139,2),(47,1),(61,1),(4943,1),(524287,1)] [4554751,6689791,7995391,14529391,16777183] [7,3,47,3,3,5,3,0,11,3,17,3,991,3,0,3,653,3,1061,3,3,31,3,17,71,3,13,3,3,7,3,29,11,3,0,3,3,311,3,223,3,37,3,7,7,3,0,3,31,3,17,3,3,31,3,7,523,3,41,3,199,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr61 | exact pr4943 | exact pr524287) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4554751 15 139 (by decide) (by decide)]
    exact @node4943_524287_4554751
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6689791 10 6533 (by decide) (by decide)]
    exact @node4943_524287_6689791
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_524287_7995391
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 14529391 4 908087 (by decide) (by decide)]
    exact @node4943_524287_14529391
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16777183 5 524287 (by decide) (by decide)]
    exact @node4943_524287_16777183

private theorem node4943_618271_1236541_7995391_15990781_29737087 : Empty ⟨29737087,587999043714529558327,302231454903657293676544,151115754234634096490039,false⟩ := by
  apply split _ [(1236541,1),(15990781,1),(29737087,1)] [] [31,467,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact pr1236541 | exact pr15990781 | exact pr29737087) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_618271_1236541_7995391_15990781 : Empty ⟨15990781,4593742683498327241,2361183241434822606848,1180591869659070100937,false⟩ := by
  apply split _ [(47,1),(4943,1),(1236541,1),(15990781,1)] [29737087] [3,31,467,3,29,7,3,3,3659,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr47 | exact pr4943 | exact pr1236541 | exact pr15990781) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 29737087 7 232321 (by decide) (by decide)]
    exact @node4943_618271_1236541_7995391_15990781_29737087

private theorem node4943_618271_1236541_7995391_29737087 : Empty ⟨29737087,293999540242828427197,151115727451828646838272,75557881842406905789629,false⟩ := by
  apply split _ [(1236541,1),(7995391,1),(29737087,1)] [] [31,3,29] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact pr1236541 | exact pr7995391 | exact pr29737087) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_618271_1236541_7995391 : Empty ⟨7995391,2296871485386384451,1180591620717411303424,590295971744300803907,false⟩ := by
  apply split _ [(47,1),(4943,1),(1236541,1),(7995391,1)] [15990781,29737087] [47,3,31,0,3,241,3,29,3,7,3,17,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr47 | exact pr4943 | exact pr1236541 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15990781 1 7995391 (by decide) (by decide)]
    exact @node4943_618271_1236541_7995391_15990781
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 29737087 7 232321 (by decide) (by decide)]
    exact @node4943_618271_1236541_7995391_29737087

private theorem node4943_618271_1236541_29737087 : Empty ⟨29737087,2243038765060087,1152921504606846976,576460962620442359,false⟩ := by
  apply split _ [(61,1),(1236541,1),(29737087,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl <;> first | exact pr61 | exact pr1236541 | exact pr29737087) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_618271_1236541 : Empty ⟨1236541,17523740941321,9007199254740992,4503601421919497,false⟩ := by
  apply split _ [(47,1),(61,1),(4943,1),(1236541,1)] [7995391,29737087] [3,47,3,3,241,3,3,17,3,7,3,0,3,1061,3,97,31,3,17,3,3,13,3,0,7,3,29,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr47 | exact pr61 | exact pr4943 | exact pr1236541) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_618271_1236541_7995391
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 29737087 7 232321 (by decide) (by decide)]
    exact @node4943_618271_1236541_29737087

private theorem node4943_618271_7995391 : Empty ⟨7995391,1148436671441808481,590295810358705651712,295148224560544779617,false⟩ := by
  apply split _ [(47,1),(4943,1),(618271,1),(7995391,1)] [] [47,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr47 | exact pr4943 | exact pr618271 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_618271 : Empty ⟨618271,8761877556451,4503599627370496,2251802532007907,false⟩ := by
  apply split _ [(47,1),(61,1),(4943,1),(618271,1)] [1236541,7995391] [3,7,3,47,0,3,17,3,11,3,17,3,991,3,0,653,3,1061,3,3,31,3,3,71,3,13,3,7,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr47 | exact pr61 | exact pr4943 | exact pr618271) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1236541 1 618271 (by decide) (by decide)]
    exact @node4943_618271_1236541
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_618271_7995391

private theorem node4943_770047_4554751_7995391 : Empty ⟨7995391,19267572011219404137546779,9903520314283042199192993792,4951766006883386863349522203,false⟩ := by
  apply split _ [(139,1),(4943,1),(770047,1),(4554751,1),(7995391,1)] [] [47,17,3,3,223] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr770047 | exact pr4554751 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_770047_4554751 : Empty ⟨4554751,146999926918443845009,75557863725914323419136,37778981218040068167313,false⟩ := by
  apply split _ [(139,1),(61,1),(4943,1),(770047,1),(4554751,1)] [7995391] [47,17,5,17,3,0,1061,3,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr4943 | exact pr770047 | exact pr4554751) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_770047_4554751_7995391

private theorem node4943_770047_7995391 : Empty ⟨7995391,587999763227341555031,302231454903657293676544,151115939149426779642967,false⟩ := by
  apply split _ [(139,2),(4943,1),(770047,1),(7995391,1)] [] [47,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr4943 | exact pr770047 | exact pr7995391) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943_770047 : Empty ⟨770047,4486082739026501,2305843009213693952,1152923263929810757,false⟩ := by
  apply split _ [(139,2),(61,1),(4943,1),(770047,1)] [4554751,7995391] [3,7,3,47,271,3,5,11,3,17,3,991,3,0,653,3,1061,11,3,0,3,3,311,3,41,3,37,3,3,31,3,523,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr61 | exact pr4943 | exact pr770047) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4554751 15 139 (by decide) (by decide)]
    exact @node4943_770047_4554751
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 7995391 17 61 (by decide) (by decide)]
    exact @node4943_770047_7995391

private theorem node4943_4554751 : Empty ⟨4554751,8972175159655009,4611686018427387904,2305849016031337313,false⟩ := by
  apply split _ [(139,1),(47,1),(61,1),(4943,1),(4554751,1)] [] [17,1061] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr61 | exact pr4943 | exact pr4554751) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4943 : Empty ⟨4943,273809116501,140737488355328,70368942940757,false⟩ := by
  apply split _ [(139,2),(47,1),(61,1),(4943,1)] [499711,524287,618271,770047,4554751] [0,3,7,3,3,11,3,0,3,991,3,3,653,3,1061,3,0,3,31,229,3,71,3,3,19,3,7,3,11,3,0,3,311,3,41,3,37,293,3,7,3,3,31,3,0,3,31,3,523,3,3,199] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr61 | exact pr4943) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 499711 13 61 (by decide) (by decide)]
    exact @node4943_499711
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 524287 19 1 (by decide) (by decide)]
    exact @node4943_524287
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 618271 5 19321 (by decide) (by decide)]
    exact @node4943_618271
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 770047 14 47 (by decide) (by decide)]
    exact @node4943_770047
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4554751 15 139 (by decide) (by decide)]
    exact @node4943_4554751
theorem exclude0_4943 : Empty (after row.state [7,13,47,61,103,4943]) := by
  have eq : after row.state [7,13,47,61,103,4943] = ⟨4943,273809116501,140737488355328,70368942940757,false⟩ := by decide +kernel
  rw [eq]
  exact @node4943

#print axioms exclude0_4943
end Core3139LeafH3
