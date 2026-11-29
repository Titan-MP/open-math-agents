import H2NextAstraDeep

/-! Explicit proper-divisor certificates for the right eighth-prime
branch of the registered height-two leaf. Search and capacity credits follow
the parent module. -/
namespace Core3139HeightTwoLeaves.NextRight
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139Candidates
open NextDeep
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option Elab.async false
private theorem pr43 : Nat.Prime 43 := by norm_num1
private theorem pr103 : Nat.Prime 103 := by norm_num1
private theorem pr127 : Nat.Prime 127 := by norm_num1
private theorem pr139 : Nat.Prime 139 := by norm_num1
private theorem pr277 : Nat.Prime 277 := by norm_num1
private theorem pr383 : Nat.Prime 383 := by norm_num1
private theorem pr4447 : Nat.Prime 4447 := by norm_num1
private theorem pr5503 : Nat.Prime 5503 := by norm_num1
private theorem pr8191 : Nat.Prime 8191 := by norm_num1
private theorem pr8863 : Nat.Prime 8863 := by norm_num1
private theorem pr8893 : Nat.Prime 8893 := by norm_num1
private theorem pr13183 : Nat.Prime 13183 := by norm_num1

private theorem node4447_5503_8191_8863_8893_13183 : Empty ⟨13183,2278149535626364250731421,77371252455336267181195264,38728542105648192262434157,false⟩ := by
  apply witness_split _ [(127,1),(383,1),(5503,1),(8191,1),(8863,1),(8893,1),(13183,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr383 | exact pr5503 | exact pr8191 | exact pr8863 | exact pr8893 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_5503_8191_8863_8893 : Empty ⟨8893,17799393322423994373461,604462909807314587353088,302589686481207904348837,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(383,1),(5503,1),(8191,1),(8863,1),(8893,1)] [13183] [5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr383 | exact pr5503 | exact pr8191 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 13183 7 103 (by decide) (by decide)]
    exact @node4447_5503_8191_8863_8893_13183

private theorem node4447_5503_8191_8863_13183 : Empty ⟨13183,1139202854484475635106559,38685626227668133590597632,19366448526236085796811503,false⟩ := by
  apply witness_split _ [(127,1),(383,1),(4447,1),(5503,1),(8191,1),(8863,1),(13183,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr383 | exact pr4447 | exact pr5503 | exact pr8191 | exact pr8863 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_5503_8191_8863 : Empty ⟨8863,8900697414238108959719,302231454903657293676544,151311856042047852315223,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(383,1),(4447,1),(5503,1),(8191,1),(8863,1)] [8893,13183] [5,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr383 | exact pr4447 | exact pr5503 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_5503_8191_8863_8893
  · rw [take_by_shift _ 13183 7 103 (by decide) (by decide)]
    exact @node4447_5503_8191_8863_13183

private theorem node4447_5503_8191_8893_13183 : Empty ⟨13183,71200205502482556408959,2417851639229258349412352,1210403493542203458952303,false⟩ := by
  apply witness_split _ [(127,1),(277,1),(383,1),(5503,1),(8191,1),(8893,1),(13183,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr127 | exact pr277 | exact pr383 | exact pr5503 | exact pr8191 | exact pr8893 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_5503_8191_8893 : Empty ⟨8893,556293800102837238119,18889465931478580854784,9456994601748233048023,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(277,1),(383,1),(5503,1),(8191,1),(8893,1)] [13183] [5,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr5503 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 13183 7 103 (by decide) (by decide)]
    exact @node4447_5503_8191_8893_13183

private theorem node4447_5503_8191 : Empty ⟨8191,278178177112033869101,9444732965739290427392,4729029010904575774717,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(277,1),(383,1),(4447,1),(5503,1),(8191,1)] [8863,8893] [5,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr4447 | exact pr5503 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node4447_5503_8191_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_5503_8191_8893

private theorem node4447_5503_8863_8893 : Empty ⟨8893,2173042769188620971,73786976294838206464,36941727076206556507,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(383,1),(5503,1),(8863,1),(8893,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr383 | exact pr5503 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_5503_8863 : Empty ⟨8863,1086643561743146009,36893488147419103232,18472940549633482153,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(383,1),(4447,1),(5503,1),(8863,1)] [8893] [5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr383 | exact pr4447 | exact pr5503 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_5503_8863_8893

private theorem node4447_5503_8893 : Empty ⟨8893,67915248455968409,2305843009213693952,1154559223751462953,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(277,1),(383,1),(5503,1),(8893,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr5503 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_5503 : Empty ⟨5503,33961442694669011,1152921504606846976,577344525809373187,false⟩ := by
  apply witness_split _ [(103,1),(127,1),(277,1),(383,1),(4447,1),(5503,1)] [8191,8863,8893] [0,0,11,0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr4447 | exact pr5503) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node4447_5503_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node4447_5503_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_5503_8893

private theorem node4447_8191_8863_8893_13183 : Empty ⟨13183,17801277490811132615201,604462909807314587353088,302621717343789254458417,false⟩ := by
  apply witness_split _ [(43,1),(127,1),(383,1),(8191,1),(8863,1),(8893,1),(13183,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr127 | exact pr383 | exact pr8191 | exact pr8863 | exact pr8893 | exact pr13183) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_8191_8863_8893 : Empty ⟨8893,139083029777254544441,4722366482869645213696,2364411506213327255497,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(383,1),(8191,1),(8863,1),(8893,1)] [13183] [3,0,3,67] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr383 | exact pr8191 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 13183 7 103 (by decide) (by decide)]
    exact @node4447_8191_8863_8893_13183

private theorem node4447_8191_8863 : Empty ⟨8863,69549334692393001139,2361183241434822606848,1182338689770681019363,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(383,1),(4447,1),(8191,1),(8863,1)] [8893] [0,3,67] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr383 | exact pr4447 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_8191_8863_8893

private theorem node4447_8191_8893 : Empty ⟨8893,4346835072582591539,147573952589676412928,73896196233904056163,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(277,1),(383,1),(8191,1),(8893,1)] [] [3,67] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_8191 : Empty ⟨8191,2173661932730775281,73786976294838206464,36952252856423179777,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(277,1),(383,1),(4447,1),(8191,1)] [8863,8893] [0,0,3,67,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr4447 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node4447_8191_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_8191_8893

private theorem node4447_8863_8893 : Empty ⟨8893,16979981660023751,576460752303423488,288659688220403767,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(383,1),(8863,1),(8893,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr383 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447_8863 : Empty ⟨8863,8490945512439629,288230376151711744,144346073711473693,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(383,1),(4447,1),(8863,1)] [8893] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr383 | exact pr4447 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_8863_8893

private theorem node4447_8893 : Empty ⟨8893,530684296494029,18014398509481984,9021633040398493,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(277,1),(383,1),(8893,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node4447 : Empty ⟨4447,265371985438991,9007199254740992,4511323752462847,false⟩ := by
  apply witness_split _ [(43,1),(103,1),(127,1),(277,1),(383,1),(4447,1)] [5503,8191,8863,8893] [0,0,11,0,3,3,0,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43 | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_by_shift _ 5503 7 43 (by decide) (by decide)]
    exact @node4447_5503
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node4447_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node4447_8863
  · rw [take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node4447_8893

private theorem node5503_8191_8863 : Empty ⟨8863,278209341259072890803,9444732965739290427392,4729558801404239143651,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(383,1),(5503,1),(8191,1),(8863,1)] [] [5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr383 | exact pr5503 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node5503_8191 : Empty ⟨8191,8695022851039511537,295147905179352825856,147815388467671696129,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(277,1),(383,1),(5503,1),(8191,1)] [8863] [5,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr5503 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node5503_8191_8863

private theorem node5503_8863 : Empty ⟨8863,33965247376275533,1152921504606846976,577409205396684061,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(383,1),(5503,1),(8863,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr383 | exact pr5503 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node5503 : Empty ⟨5503,1061533738376207,36028797018963968,18046073552395519,false⟩ := by
  apply witness_split _ [(139,1),(103,1),(127,1),(277,1),(383,1),(5503,1)] [8191,8863] [0,11,0,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr5503) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node5503_8191
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node5503_8863

private theorem node8191_8863 : Empty ⟨8863,2173905446872639343,73786976294838206464,36956392596834868831,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(103,1),(127,1),(383,1),(8191,1),(8863,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr43 | exact pr103 | exact pr127 | exact pr383 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node8191 : Empty ⟨8191,67942210175304197,2305843009213693952,1155017572980171349,false⟩ := by
  apply witness_split _ [(139,1),(43,1),(103,1),(127,1),(277,1),(383,1),(8191,1)] [8863] [0,17,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr43 | exact pr103 | exact pr127 | exact pr277 | exact pr383 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node8191_8863
theorem step {R : Finset ℕ} {T : ℚ} (lo : (l:ℚ)/u ≤ T) (hi : T<2)
    (M : Model false F T (after base [127,277,383]) R) :
    ∃ q ∈ ([823,1531] : List ℕ), Prefix R [q] := by
  have eq : after base [127,277,383] = (⟨383,8294739369467,281474976710656,141010569280939,false⟩ : State) := by
    rw [state_at_stem]
    simp only [after]
    rw [take_by_shift _ 127 7 1 (by decide) (by decide), take_by_shift _ 277 1 139 (by decide) (by decide), take_by_shift _ 383 7 3 (by decide) (by decide)]
    rfl
  rw [eq] at M
  obtain ⟨p,hp,pref⟩ := cover_sound (by decide : 0<l) (by decide : 0<u) lo hi 1 1
    (paths:=[[823],[1531],[4447],[5503],[8191]]) (stock:=[(139,1),(43,1),(103,1),(127,1),(277,1),(383,1)])
    (by decide +kernel) (by decide +kernel) M (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨823,by decide,pref⟩
  · exact ⟨1531,by decide,pref⟩
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 4447 5 139 (by decide) (by decide)] at child
    exact (node4447 lo hi child).elim
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 5503 7 43 (by decide) (by decide)] at child
    exact (node5503 lo hi child).elim
  · have child := advance M pref
    simp only [after] at child
    rw [take_by_shift _ 8191 13 1 (by decide) (by decide)] at child
    exact (node8191 lo hi child).elim

#print axioms step
end Core3139HeightTwoLeaves.NextRight
