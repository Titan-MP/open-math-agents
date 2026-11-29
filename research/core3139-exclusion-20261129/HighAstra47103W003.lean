import HighAstra47103W002

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_131_277_487_523_751_823_4447_8191_8863_8893_15583_16381 : Excluded (⟨16381,2477918164843591518649241343,4951760157141521099596496896,2477918164843591518649241343,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8893,1),(8863,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [19751] [3,5,37,5,13,7,67,5,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8893 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,19822341706693307446270216997,39614081257132168796771975168,19822341706693307446270216997,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_8863_8893_15583 : Excluded (⟨15583,1239034716331961304514738773,2475880078570760549798248448,1239034716331961304514738773,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(8863,1),(8191,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [19751,16381] [3,5,5,37,5,7,67,0,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime8863 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,9911775893994559629595222967,19807040628566084398385987584,9911775893994559629595222967,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863_8893_15583_16381

theorem w127_131_277_487_523_751_823_4447_8191_8863_8893_16381 : Excluded (⟨16381,77439911844884108938085127,154742504910672534362390528,77439911844884108938085127,false⟩ : State) := by
  apply split _ [(16381,1),(8893,1),(8863,1),(823,1),(751,1),(523,1),(487,1),(127,1),(3,1)] [19751] [3,5,37,5,5,7,67,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8893 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,619487929869706778305435133,1237940039285380274899124224,619487929869706778305435133,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_8863_8893 : Excluded (⟨8893,38722319633810251896212397,77371252455336267181195264,38722319633810251896212397,false⟩ : State) := by
  apply split _ [(8893,1),(8863,1),(8191,1),(823,1),(751,1),(523,1),(487,1),(127,1),(3,1)] [15583,9011,19751,16381] [3,11,5,73,0,13,5,7,3,0,67,3,5,0,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8863 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863_8893_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,154872091531408868103315539,309485009821345068724781056,154872091531408868103315539,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,309762873668443209883390463,618970019642690137449562112,309762873668443209883390463,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863_8893_16381

theorem w127_131_277_487_523_751_823_4447_8191_8863_16381 : Excluded (⟨16381,38724309903766966428389133,77371252455336267181195264,38724309903766966428389133,false⟩ : State) := by
  apply split _ [(16381,1),(8863,1),(4447,1),(823,1),(751,1),(523,1),(487,1),(127,1),(3,1)] [19751] [3,5,67,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8863 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,309778795021993257969669407,618970019642690137449562112,309778795021993257969669407,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_8863 : Excluded (⟨8863,19363336940464881387884463,38685626227668133590597632,19363336940464881387884463,false⟩ : State) := by
  apply split _ [(8863,1),(8191,1),(4447,1),(823,1),(751,1),(523,1),(487,1),(127,1),(3,1)] [15583,9011,19751,8893,16381] [3,11,5,73,0,13,5,7,3,0,67,3,5,0,0,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime8191 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,77444753293621414197171281,154742504910672534362390528,77444753293621414197171281,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,154898852940916108664279477,309485009821345068724781056,154898852940916108664279477,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863_8893
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863_16381

theorem w127_131_277_487_523_751_823_4447_8191_15583_16381 : Excluded (⟨16381,38726193957441829363158663,77371252455336267181195264,38726193957441829363158663,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(4447,1),(823,1),(751,1),(523,1),(277,1),(127,1),(3,1)] [19751] [3,3,5,67,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,309793866688308453524401277,618970019642690137449562112,309793866688308453524401277,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_15583 : Excluded (⟨15583,19364279024809597967989293,38685626227668133590597632,19364279024809597967989293,false⟩ : State) := by
  apply split _ [(15583,1),(8191,1),(4447,1),(823,1),(751,1),(523,1),(277,1),(127,1),(3,1)] [19751,16381] [3,5,3,5,67,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8191 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,154906389234108695611890047,309485009821345068724781056,154906389234108695611890047,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_15583_16381

theorem w127_131_277_487_523_751_823_4447_8191_8893_15583_16381 : Excluded (⟨16381,77443679528565367332262197,154742504910672534362390528,77443679528565367332262197,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8893,1),(823,1),(751,1),(523,1),(277,1),(127,1),(3,1)] [19751] [3,3,5,67,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8893 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,619518069813161024779064663,1237940039285380274899124224,619518069813161024779064663,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_8893_15583 : Excluded (⟨15583,38724203590652519615320167,77371252455336267181195264,38724203590652519615320167,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(8191,1),(823,1),(751,1),(523,1),(277,1),(127,1),(3,1)] [19751,16381] [3,5,3,5,67,0,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,309777944560136863070955293,618970019642690137449562112,309777944560136863070955293,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8893_15583_16381

theorem w127_131_277_487_523_751_823_4447_8191_8893_16381 : Excluded (⟨16381,2420270290086076743297933,4835703278458516698824704,2420270290086076743297933,false⟩ : State) := by
  apply split _ [(16381,1),(8893,1),(823,1),(751,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [19751] [3,3,5,67,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8893 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,19361182057306643076904607,38685626227668133590597632,19361182057306643076904607,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191_8893 : Excluded (⟨8893,1210209019357490666281263,2417851639229258349412352,1210209019357490666281263,false⟩ : State) := by
  apply split _ [(8893,1),(8191,1),(823,1),(751,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [15583,9011,19751,16381] [3,11,5,73,3,5,0,13,5,7,3,0,67,3,5,0,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8191 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8893_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,4840298922960651750492881,9671406556917033397649408,4840298922960651750492881,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,9681181993248196901466677,19342813113834066795298816,9681181993248196901466677,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8893_16381

theorem w127_131_277_487_523_751_823_4447_8191_16381 : Excluded (⟨16381,1210271222311119226070607,2417851639229258349412352,1210271222311119226070607,false⟩ : State) := by
  apply split _ [(16381,1),(4447,1),(823,1),(751,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [19751] [3,3,5,67,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,9681679591683643513212053,19342813113834066795298816,9681679591683643513212053,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8191 : Excluded (⟨8191,605172552466294950292677,1208925819614629174706176,605172552466294950292677,false⟩ : State) := by
  apply split _ [(8191,1),(4447,1),(823,1),(751,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [8863,15583,9011,8893,16381] [3,11,5,73,0,3,5,0,13,3,5,7,3,0,67,3,5,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8191 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,2420421602429553394179899,4835703278458516698824704,2420421602429553394179899,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_8893
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191_16381

theorem w127_131_277_487_523_751_823_4447_8863_15583 : Excluded (⟨15583,75642415046931172934937,151115727451828646838272,75642415046931172934937,false⟩ : State) := by
  apply split _ [(15583,1),(8863,1),(4447,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [] [3,5,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8863 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_4447_8863_8893_15583 : Excluded (⟨15583,151267820331090380236203,302231454903657293676544,151267820331090380236203,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(8863,1),(823,1),(751,1),(523,1),(127,1),(3,1)] [19751] [3,5,5,67,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,1210081295811812920228937,2417851639229258349412352,1210081295811812920228937,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8863_8893 : Excluded (⟨8893,4727422736394854339667,9444732965739290427392,4727422736394854339667,false⟩ : State) := by
  apply split _ [(8893,1),(8863,1),(823,1),(751,1),(523,1),(487,1),(127,1),(3,1)] [15583,9011] [3,11,5,73,0,13,5,7,3,0,67,3,5,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8863_8893_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,18907592666513108058029,37778931862957161709568,18907592666513108058029,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_8863 : Excluded (⟨8863,2363977162796347379793,4722366482869645213696,2363977162796347379793,false⟩ : State) := by
  apply split _ [(8863,1),(4447,1),(823,1),(751,1),(523,1),(487,1),(127,1),(3,1)] [15583,9011,8893] [3,11,5,73,0,13,5,7,3,0,3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8863_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,9454859393678600194991,18889465931478580854784,9454859393678600194991,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8863_8893

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863_15583_16381 : Excluded (⟨16381,9911137275777448362037481229,19807040628566084398385987584,9911137275777448362037481229,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8863,1),(6007,1),(4447,1),(823,1),(523,1),(127,1),(3,1)] [19751,26681] [3,5,37,5,13,5,0,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8863 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,79285083974840171161847829791,158456325028528675187087900672,79285083974840171161847829791,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 26681 1 13341 (by decide) (by decide)]
    exact @no_three (⟨26681,19821531643431384435014019689,39614081257132168796771975168,19821531643431384435014019689,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863_15583 : Excluded (⟨15583,4955871157187783379125145519,9903520314283042199192993792,4955871157187783379125145519,false⟩ : State) := by
  apply split _ [(15583,1),(8863,1),(8191,1),(6007,1),(4447,1),(823,1),(523,1),(127,1),(3,1)] [19751,16381] [3,5,5,37,5,13,5,0,3,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8863 | exact prime8191 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,39644962019285504058769035701,79228162514264337593543950336,39644962019285504058769035701,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863_15583_16381

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863_8893_15583_16381 : Excluded (⟨16381,19820045827184359856892134151,39614081257132168796771975168,19820045827184359856892134151,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8893,1),(8863,1),(6007,1),(823,1),(523,1),(127,1),(3,1)] [19751] [3,7,5,3,37,5,3,13,5,0,3,5,5,5,181] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8893 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,158552339057399065019634079229,316912650057057350374175801344,158552339057399065019634079229,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863_8893_15583 : Excluded (⟨15583,9910627884162571978988063661,19807040628566084398385987584,9910627884162571978988063661,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(8863,1),(8191,1),(6007,1),(823,1),(523,1),(127,1),(3,1)] [19751,16381] [3,5,5,37,5,13,5,0,3,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime8863 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,79281009048236111444711723519,158456325028528675187087900672,79281009048236111444711723519,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863_8893_15583_16381

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863_8893_16381 : Excluded (⟨16381,619416179030917233543378639,1237940039285380274899124224,619416179030917233543378639,false⟩ : State) := by
  apply split _ [(16381,1),(8893,1),(8863,1),(6007,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [19751] [3,5,37,5,5,13,5,0,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8893 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,4955078554896576054967708181,9903520314283042199192993792,4955078554896576054967708181,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863_8893 : Excluded (⟨8893,309726996058985596725097029,618970019642690137449562112,309726996058985596725097029,false⟩ : State) := by
  apply split _ [(8893,1),(8863,1),(8191,1),(6007,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [15583,19751,16381] [3,11,5,5,73,37,0,13,5,5,7,13,3,5,5,0,41,3,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8863 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863_8893_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,2477690522138932572263017991,4951760157141521099596496896,2477690522138932572263017991,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863_8893_16381

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863_16381 : Excluded (⟨16381,309742915568479583668886181,618970019642690137449562112,309742915568479583668886181,false⟩ : State) := by
  apply split _ [(16381,1),(8863,1),(6007,1),(4447,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [19751] [3,5,37,5,5,13,5,0,3,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8863 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,2477817871767128496170178599,4951760157141521099596496896,2477817871767128496170178599,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191_8863 : Excluded (⟨8863,154880912119004717039975991,309485009821345068724781056,154880912119004717039975991,false⟩ : State) := by
  apply split _ [(8863,1),(8191,1),(6007,1),(4447,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [15583,19751,8893,16381] [3,11,5,5,73,37,0,13,5,5,7,3,5,0,0,3,41,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime8191 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,1238984566732467463044376589,2475880078570760549798248448,1238984566732467463044376589,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863_8893
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863_16381

theorem w127_131_277_487_523_751_823_4447_6007_8191_15583_16381 : Excluded (⟨16381,309757985489151889460045391,618970019642690137449562112,309757985489151889460045391,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(6007,1),(4447,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [19751] [3,5,37,3,5,0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,2477938425028853369269079189,4951760157141521099596496896,2477938425028853369269079189,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191_15583 : Excluded (⟨15583,154888447539322576556207301,309485009821345068724781056,154888447539322576556207301,false⟩ : State) := by
  apply split _ [(15583,1),(8191,1),(6007,1),(4447,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [19751,16381] [3,5,3,5,0,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8191 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,1239044847042997249721203079,2475880078570760549798248448,1239044847042997249721203079,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_15583_16381

theorem w127_131_277_487_523_751_823_4447_6007_8191_8893_15583_16381 : Excluded (⟨16381,619446315483478244427295629,1237940039285380274899124224,619446315483478244427295629,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8893,1),(6007,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [26591,19751] [3,5,37,3,0,5,13,5,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8893 | exact prime6007 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 26591 5 831 (by decide) (by decide)]
    exact @no_three (⟨26591,19821536672708989166746351469,39614081257132168796771975168,19821536672708989166746351469,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,4955319634311129528425887391,9903520314283042199192993792,4955319634311129528425887391,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191_8893_15583 : Excluded (⟨15583,309742065205126079000303919,618970019642690137449562112,309742065205126079000303919,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(8191,1),(6007,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [19751,16381] [3,5,5,37,3,5,13,5,0,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,2477811069204716559876469301,4951760157141521099596496896,2477811069204716559876469301,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8893_15583_16381

end Core3139HighClosure.Astra47103
