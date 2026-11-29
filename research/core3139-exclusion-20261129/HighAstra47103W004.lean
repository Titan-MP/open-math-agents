import HighAstra47103W003

namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighClosure.Tree
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem w127_131_277_487_523_751_823_4447_6007_8191_8893_16381 : Excluded (⟨16381,19358939590608605854847781,38685626227668133590597632,19358939590608605854847781,false⟩ : State) := by
  apply split _ [(16381,1),(8893,1),(6007,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [19751] [3,5,37,3,5,5,13,5,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8893 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,154863675923090552547224999,309485009821345068724781056,154863675923090552547224999,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191_8893 : Excluded (⟨8893,9680060691451992586353591,19342813113834066795298816,9680060691451992586353591,false⟩ : State) := by
  apply split _ [(8893,1),(8191,1),(6007,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [15583,19751,16381] [3,11,5,5,73,37,3,5,0,13,5,5,7,3,5,0,41,3,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8893_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,77436564891400690795086989,154742504910672534362390528,77436564891400690795086989,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8893_16381

theorem w127_131_277_487_523_751_823_4447_6007_8191_16381 : Excluded (⟨16381,9680558232254185340886999,19342813113834066795298816,9680558232254185340886999,false⟩ : State) := by
  apply split _ [(16381,1),(6007,1),(4447,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [19751] [3,3,5,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,77440545016303124612336621,154742504910672534362390528,77440545016303124612336621,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8191 : Excluded (⟨8191,4840574597423480381368989,9671406556917033397649408,4840574597423480381368989,false⟩ : State) := by
  apply split _ [(8191,1),(6007,1),(4447,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [8863,15583,19751,8893,16381] [3,11,5,73,0,3,5,0,13,3,5,7,3,5,0,0,3,41,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8191 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,38722636238846156748650831,77371252455336267181195264,38722636238846156748650831,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_8893
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191_16381

theorem w127_131_277_487_523_751_823_4447_6007_8863_15583 : Excluded (⟨15583,605038598118396212809809,1208925819614629174706176,605038598118396212809809,false⟩ : State) := by
  apply split _ [(15583,1),(8863,1),(6007,1),(4447,1),(823,1),(523,1),(127,1),(3,1)] [19751] [3,5,5,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8863 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,4840063730836955690241611,9671406556917033397649408,4840063730836955690241611,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8863_8893_15583 : Excluded (⟨15583,1209941140784101083993171,2417851639229258349412352,1209941140784101083993171,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(8863,1),(6007,1),(823,1),(523,1),(127,1),(3,1)] [19751] [3,5,5,0,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,9679039073157869789367809,19342813113834066795298816,9679039073157869789367809,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8863_8893 : Excluded (⟨8893,37813087053959906815419,75557863725914323419136,37813087053959906815419,false⟩ : State) := by
  apply split _ [(8893,1),(8863,1),(6007,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [15583,19751] [3,11,5,73,0,13,5,7,3,5,0,41,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8863_8893_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,302489381289089558327801,604462909807314587353088,302489381289089558327801,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8863 : Excluded (⟨8863,18908669529850411065801,37778931862957161709568,18908669529850411065801,false⟩ : State) := by
  apply split _ [(8863,1),(6007,1),(4447,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [15583,8893] [3,11,5,73,0,13,5,7,3,5,0,3,41,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8863_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8863_8893

theorem w127_131_277_487_523_751_823_4447_6007_15583 : Excluded (⟨15583,18909589493263652369211,37778931862957161709568,18909589493263652369211,false⟩ : State) := by
  apply split _ [(15583,1),(6007,1),(4447,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [] [3,5,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_4447_6007_8893_15583 : Excluded (⟨15583,37814926773913573312209,75557863725914323419136,37814926773913573312209,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(6007,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [19751] [3,5,3,5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime6007 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,302504098303591327051211,604462909807314587353088,302504098303591327051211,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447_6007_8893 : Excluded (⟨8893,1181792295379317859401,2361183241434822606848,1181792295379317859401,false⟩ : State) := by
  apply split _ [(8893,1),(6007,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [15583] [3,11,5,73,3,5,0,13,5,7,3,5,41,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8893_15583

theorem w127_131_277_487_523_751_823_4447_6007 : Excluded (⟨6007,590962592775421850979,1180591620717411303424,590962592775421850979,false⟩ : State) := by
  apply split _ [(6007,1),(4447,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [8191,6143,8863,15583,8893] [0,3,0,11,3,5,5,73,0,17,5,3,0,13,3,5,5,7,29,3,5,0,41] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime6007 | exact prime4447 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8191
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,1210094402473138810187999,2417851639229258349412352,1210094402473138810187999,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007_8893

theorem w127_131_277_487_523_751_823_4447_8893_15583 : Excluded (⟨15583,4727652739671898378137,9444732965739290427392,4727652739671898378137,false⟩ : State) := by
  apply split _ [(15583,1),(8893,1),(823,1),(751,1),(523,1),(277,1),(127,1),(3,1)] [] [3,5,3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8893 | exact prime823 | exact prime751 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_4447_8893 : Excluded (⟨8893,147748628904589264593,295147905179352825856,147748628904589264593,false⟩ : State) := by
  apply split _ [(8893,1),(823,1),(751,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [15583,9011] [3,11,5,73,5,0,13,5,7,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8893 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8893_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,590928936999224972591,1180591620717411303424,590928936999224972591,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_4447 : Excluded (⟨4447,73882621470674514747,147573952589676412928,73882621470674514747,false⟩ : State) := by
  apply split _ [(4447,1),(823,1),(751,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [8191,6143,8863,5843,6007,9011,4937,8893] [0,0,11,3,5,73,0,17,5,3,0,13,3,5,7,0,3,5,0,29,3,0,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4447 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8191
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @no_three (⟨6143,151286981231451181363607,302231454903657293676544,151286981231451181363607,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8863
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @no_three (⟨5843,295479915984360841661,590295810358705651712,295479915984360841661,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_6007
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,295497692886039969989,590295810358705651712,295497692886039969989,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 4937 1 2469 (by decide) (by decide)]
    exact @no_three (⟨4937,147735318833827492631,295147905179352825856,147735318833827492631,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_4447_8893

theorem w127_131_277_487_523_751_823_8863 : Excluded (⟨8863,73890898499818368741,147573952589676412928,73890898499818368741,false⟩ : State) := by
  apply split _ [(8863,1),(823,1),(751,1),(523,1),(487,1),(139,1),(127,1),(3,1)] [9011] [11,73,3,11,13,7,3,0,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime823 | exact prime751 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 9011 2 2253 (by decide) (by decide)]
    exact @no_three (⟨9011,295530797328834141467,590295810358705651712,295530797328834141467,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_17791 : Excluded (⟨17791,19365563899878826054629117,38685626227668133590597632,19365563899878826054629117,false⟩ : State) := by
  apply split _ [(17791,1),(8191,1),(6007,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

theorem w127_131_277_487_523_751_823_6007_8191_8863_17791 : Excluded (⟨17791,619628133013090380224468823,1237940039285380274899124224,619628133013090380224468823,false⟩ : State) := by
  apply split _ [(17791,1),(8863,1),(8191,1),(6007,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [19751] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime8863 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,4956774100907876913654711917,9903520314283042199192993792,4956774100907876913654711917,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_8863_15583_17791 : Excluded (⟨17791,19826827919390117854287264207,39614081257132168796771975168,19826827919390117854287264207,false⟩ : State) := by
  apply split _ [(17791,1),(15583,1),(8863,1),(8191,1),(6007,1),(823,1),(523,1),(127,1),(3,1)] [19751] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime15583 | exact prime8863 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,158606593048146706253555186453,316912650057057350374175801344,158606593048146706253555186453,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_8863_15583_16381_17791 : Excluded (⟨17791,39651235276221404049698409837,79228162514264337593543950336,39651235276221404049698409837,false⟩ : State) := by
  apply split _ [(17791,1),(16381,1),(15583,1),(8863,1),(6007,1),(823,1),(523,1),(127,1),(3,1)] [19751] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime16381 | exact prime15583 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,317193822576204516559576060223,633825300114114700748351602688,317193822576204516559576060223,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_8863_15583_16381 : Excluded (⟨16381,309792687504624538413134673,618970019642690137449562112,309792687504624538413134673,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(8863,1),(6007,1),(823,1),(523,1),(139,1),(127,1),(3,1)] [17791,19751] [3,0,5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863_15583_16381_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,2478216027097545264559669067,4951760157141521099596496896,2478216027097545264559669067,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_8863_15583 : Excluded (⟨15583,154905799606274317449605403,309485009821345068724781056,154905799606274317449605403,false⟩ : State) := by
  apply split _ [(15583,1),(8863,1),(8191,1),(6007,1),(823,1),(523,1),(139,1),(127,1),(3,1)] [17791,19751,16381] [3,5,0,5,0,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8863 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863_15583_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,1239183656550637522862355737,2475880078570760549798248448,1239183656550637522862355737,false⟩ : State) rfl (by decide +kernel)
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863_15583_16381

theorem w127_131_277_487_523_751_823_6007_8191_8863_16381_17791 : Excluded (⟨17791,1239180618592044136058725893,2475880078570760549798248448,1239180618592044136058725893,false⟩ : State) := by
  apply split _ [(17791,1),(16381,1),(8863,1),(6007,1),(823,1),(523,1),(487,1),(127,1),(3,1)] [19751] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime16381 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,9912943052981556796798661447,19807040628566084398385987584,9912943052981556796798661447,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_8863_16381 : Excluded (⟨16381,9681642739828797420727497,19342813113834066795298816,9681642739828797420727497,false⟩ : State) := by
  apply split _ [(16381,1),(8863,1),(6007,1),(823,1),(523,1),(487,1),(139,1),(127,1),(3,1)] [17791,19751] [3,0,5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime8863 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863_16381_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,77449220637650294798213363,154742504910672534362390528,77449220637650294798213363,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_8863 : Excluded (⟨8863,4841116884313392324838467,9671406556917033397649408,4841116884313392324838467,false⟩ : State) := by
  apply split _ [(8863,1),(8191,1),(6007,1),(823,1),(523,1),(487,1),(139,1),(127,1),(3,1)] [17791,15583,16381] [3,11,5,73,3,0,11,0,13,5,7,3,5,41,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime8863 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863_15583
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_8863_16381

theorem w127_131_277_487_523_751_823_6007_8191_15583_17791 : Excluded (⟨17791,619658279777847528561161253,1237940039285380274899124224,619658279777847528561161253,false⟩ : State) := by
  apply split _ [(17791,1),(15583,1),(8191,1),(6007,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [19751] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime15583 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,4957015262815822817582622887,9903520314283042199192993792,4957015262815822817582622887,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_15583_16381_17791 : Excluded (⟨17791,1239240908441084161318567023,2475880078570760549798248448,1239240908441084161318567023,false⟩ : State) := by
  apply split _ [(17791,1),(16381,1),(15583,1),(6007,1),(823,1),(523,1),(277,1),(127,1),(3,1)] [19751] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime16381 | exact prime15583 | exact prime6007 | exact prime823 | exact prime523 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,9913425347355145107413129717,19807040628566084398385987584,9913425347355145107413129717,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_15583_16381 : Excluded (⟨16381,9682113780749294498526267,19342813113834066795298816,9682113780749294498526267,false⟩ : State) := by
  apply split _ [(16381,1),(15583,1),(6007,1),(823,1),(523,1),(277,1),(139,1),(127,1),(3,1)] [17791,19751] [3,0,3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime16381 | exact prime15583 | exact prime6007 | exact prime823 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_15583_16381_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,77452988774232205605667193,154742504910672534362390528,77452988774232205605667193,false⟩ : State) rfl (by decide +kernel)

theorem w127_131_277_487_523_751_823_6007_8191_15583 : Excluded (⟨15583,4841352419151301583384937,9671406556917033397649408,4841352419151301583384937,false⟩ : State) := by
  apply split _ [(15583,1),(8191,1),(6007,1),(823,1),(523,1),(277,1),(139,1),(127,1),(3,1)] [17791,16381] [3,5,0,3,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime15583 | exact prime8191 | exact prime6007 | exact prime823 | exact prime523 | exact prime277 | exact prime139 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 17791 7 139 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_15583_17791
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @w127_131_277_487_523_751_823_6007_8191_15583_16381

theorem w127_131_277_487_523_751_823_6007_8191_16381_17791 : Excluded (⟨17791,38728763550716035844326647,77371252455336267181195264,38728763550716035844326647,false⟩ : State) := by
  apply split _ [(17791,1),(16381,1),(6007,1),(823,1),(523,1),(487,1),(277,1),(127,1),(3,1)] [19751] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17791 | exact prime16381 | exact prime6007 | exact prime823 | exact prime523 | exact prime487 | exact prime277 | exact prime127 | exact prime3) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · intro _
    rw [Core3139HeightTwoLeaves.take_by_shift _ 19751 3 2469 (by decide) (by decide)]
    exact @no_three (⟨19751,309814422393759588481691213,618970019642690137449562112,309814422393759588481691213,false⟩ : State) rfl (by decide +kernel)

end Core3139HighClosure.Astra47103
