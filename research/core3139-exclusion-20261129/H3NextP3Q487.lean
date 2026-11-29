import H3NextWitness

namespace Core3139LeafH3
open Core3139Prefix Core3139LowFrontier NextWitness
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

private theorem pr3 : Nat.Prime 3 := by norm_num1
private theorem pr13 : Nat.Prime 13 := by norm_num1
private theorem pr47 : Nat.Prime 47 := by norm_num1
private theorem pr139 : Nat.Prime 139 := by norm_num1
private theorem pr277 : Nat.Prime 277 := by norm_num1
private theorem pr487 : Nat.Prime 487 := by norm_num1
private theorem pr563 : Nat.Prime 563 := by norm_num1
private theorem pr751 : Nat.Prime 751 := by norm_num1
private theorem pr1663 : Nat.Prime 1663 := by norm_num1
private theorem pr1667 : Nat.Prime 1667 := by norm_num1
private theorem pr2251 : Nat.Prime 2251 := by norm_num1
private theorem pr3323 : Nat.Prime 3323 := by norm_num1
private theorem pr3613 : Nat.Prime 3613 := by norm_num1
private theorem pr4447 : Nat.Prime 4447 := by norm_num1
private theorem pr5843 : Nat.Prime 5843 := by norm_num1
private theorem pr6007 : Nat.Prime 6007 := by norm_num1
private theorem pr6143 : Nat.Prime 6143 := by norm_num1
private theorem pr8191 : Nat.Prime 8191 := by norm_num1
private theorem pr8863 : Nat.Prime 8863 := by norm_num1
private theorem pr8893 : Nat.Prime 8893 := by norm_num1
private theorem pr9007 : Nat.Prime 9007 := by norm_num1
private theorem pr15583 : Nat.Prime 15583 := by norm_num1
private theorem pr16381 : Nat.Prime 16381 := by norm_num1

private theorem node487_563_1663_2251_4447_8191_8863_8893_15583_16381 : Empty ⟨16381,75316176900832031664541,38685626227668133590597632,19356257463513832137787037,false⟩ := by
  apply split _ [(1663,1),(2251,1),(8863,1),(8893,1),(15583,1),(16381,1)] [] [3,5,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1663 | exact pr2251 | exact pr8863 | exact pr8893 | exact pr15583 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447_8191_8863_8893_15583 : Empty ⟨15583,37660387338667674217951,19342813113834066795298816,9678719546037592274013407,false⟩ := by
  apply split _ [(1663,1),(2251,1),(8191,1),(8863,1),(8893,1),(15583,1)] [16381] [3,5,5,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1663 | exact pr2251 | exact pr8191 | exact pr8863 | exact pr8893 | exact pr15583) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863_8893_15583_16381

private theorem node487_563_1663_2251_4447_8191_8863_8893_16381 : Empty ⟨16381,2353781566495873671349,1208925819614629174706176,604921862589439533536693,false⟩ := by
  apply split _ [(487,1),(1663,1),(2251,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr2251 | exact pr8863 | exact pr8893 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447_8191_8863_8893 : Empty ⟨8893,1176962628115969796839,604462909807314587353088,302479395425804237787623,false⟩ := by
  apply split _ [(487,1),(1663,1),(2251,1),(8191,1),(8863,1),(8893,1)] [15583,16381] [3,5,5,0,3,11,53,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr2251 | exact pr8191 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863_8893_15583
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863_8893_16381

private theorem node487_563_1663_2251_4447_8191_8863_15583_16381 : Empty ⟨16381,37662323026875075319039,19342813113834066795298816,9679217017906894356993023,false⟩ := by
  apply split _ [(1663,1),(2251,1),(4447,1),(8863,1),(15583,1),(16381,1)] [] [3,5,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1663 | exact pr2251 | exact pr4447 | exact pr8863 | exact pr15583 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447_8191_8863_15583 : Empty ⟨15583,18832311086816051641429,9671406556917033397649408,4839903949311725271847253,false⟩ := by
  apply split _ [(1663,1),(2251,1),(4447,1),(8191,1),(8863,1),(15583,1)] [16381] [3,5,0,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1663 | exact pr2251 | exact pr4447 | exact pr8191 | exact pr8863 | exact pr15583) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863_15583_16381

private theorem node487_563_1663_2251_4447_8191_8863_16381 : Empty ⟨16381,1177023122254261803271,604462909807314587353088,302494942419345283440647,false⟩ := by
  apply split _ [(487,1),(1663,1),(2251,1),(4447,1),(8863,1),(16381,1)] [] [3,5,3,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr2251 | exact pr4447 | exact pr8863 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447_8191_8863 : Empty ⟨8863,588547487600552983981,302231454903657293676544,151256704313342116883117,false⟩ := by
  apply split _ [(487,1),(1663,1),(2251,1),(4447,1),(8191,1),(8863,1)] [8893,15583,16381] [3,0,0,3,53,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr2251 | exact pr4447 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863_8893
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863_15583
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863_16381

private theorem node487_563_1663_2251_4447_8191_8893_15583_16381 : Empty ⟨16381,2353896085019798349439,1208925819614629174706176,604951293850088175805823,false⟩ := by
  apply split _ [(277,1),(1663,1),(2251,1),(8893,1),(15583,1),(16381,1)] [] [3,5,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr1663 | exact pr2251 | exact pr8893 | exact pr15583 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447_8191_8893_15583 : Empty ⟨15583,1177019890873400175829,604462909807314587353088,302494111954463845188053,false⟩ := by
  apply split _ [(277,1),(1663,1),(2251,1),(8191,1),(8893,1),(15583,1)] [16381] [3,5,0,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr1663 | exact pr2251 | exact pr8191 | exact pr8893 | exact pr15583) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8893_15583_16381

private theorem node487_563_1663_2251_4447_8191_8893_16381 : Empty ⟨16381,73563973137691188871,37778931862957161709568,18905941096386635539847,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(2251,1),(8893,1),(16381,1)] [] [3,5,11,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr2251 | exact pr8893 | exact pr16381) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447_8191_8893 : Empty ⟨8893,36784231974289025581,18889465931478580854784,9453547617392279574317,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(2251,1),(8191,1),(8893,1)] [15583,16381] [3,0,3,53,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr2251 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 15583 5 487 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8893_15583
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 16381 1 8191 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8893_16381

private theorem node487_563_1663_2251_4447_8191 : Empty ⟨8191,18394184143670673199,9444732965739290427392,4727305324923363012143,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(2251,1),(4447,1),(8191,1)] [8863,8893] [0,3,53,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr2251 | exact pr4447 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8863
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191_8893

private theorem node487_563_1663_2251_4447_8863_8893 : Empty ⟨8893,143689736065922329,73786976294838206464,36928262168942038553,false⟩ := by
  apply split _ [(487,1),(1663,1),(2251,1),(8863,1),(8893,1)] [] [3,53] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr2251 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447_8863 : Empty ⟨8863,71852946844164691,36893488147419103232,18466207338950325587,false⟩ := by
  apply split _ [(487,1),(1663,1),(2251,1),(4447,1),(8863,1)] [8893] [0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr2251 | exact pr4447 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8863_8893

private theorem node487_563_1663_2251_4447_8893 : Empty ⟨8893,4490810886862291,2305843009213693952,1154138397923608787,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(2251,1),(8893,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr2251 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_4447 : Empty ⟨4447,2245657934766289,1152921504606846976,577134089234936273,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(2251,1),(4447,1)] [8191,8863,8893] [0,0,7,3,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr2251 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8191
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8863
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447_8893

private theorem node487_563_1663_2251_8191_8863 : Empty ⟨8863,18396244833927786097,9444732965739290427392,4727834922319441026929,false⟩ := by
  apply split _ [(139,1),(487,1),(1663,1),(2251,1),(8191,1),(8863,1)] [] [3,53,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr487 | exact pr1663 | exact pr2251 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251_8191 : Empty ⟨8191,574947514272593563,295147905179352825856,147761511168056545691,false⟩ := by
  apply split _ [(139,1),(277,1),(487,1),(1663,1),(2251,1),(8191,1)] [8863] [3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr487 | exact pr1663 | exact pr2251 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_563_1663_2251_8191_8863

private theorem node487_563_1663_2251_8863 : Empty ⟨8863,2245909514580367,1152921504606846976,577198745247154319,false⟩ := by
  apply split _ [(139,1),(487,1),(1663,1),(2251,1),(8863,1)] [] [3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr487 | exact pr1663 | exact pr2251 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_2251 : Empty ⟨2251,70192591169893,36028797018963968,18039495930662501,false⟩ := by
  apply split _ [(139,1),(277,1),(487,1),(1663,1),(2251,1)] [4447,8191,8863] [3,0,7,3,5,3,5,3,3,0,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr487 | exact pr1663 | exact pr2251) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_563_1663_2251_4447
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_563_1663_2251_8191
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_563_1663_2251_8863

private theorem node487_563_1663_4447_8191_8863_8893_9007 : Empty ⟨9007,4709419098818542852123,2417851639229258349412352,1210320708396365512995611,false⟩ := by
  apply split _ [(487,1),(1663,1),(8191,1),(8863,1),(8893,1),(9007,1)] [] [53] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr8191 | exact pr8863 | exact pr8893 | exact pr9007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_4447_8191_8863_8893 : Empty ⟨8893,294371372558547754607,151115727451828646838272,75653442747546772933999,false⟩ := by
  apply split _ [(487,1),(563,1),(1663,1),(8191,1),(8863,1),(8893,1)] [9007] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr563 | exact pr1663 | exact pr8191 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 9007 4 563 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191_8863_8893_9007

private theorem node487_563_1663_4447_8191_8863_9007 : Empty ⟨9007,2354974331771737328617,1208925819614629174706176,605228403265336493454569,false⟩ := by
  apply split _ [(487,1),(1663,1),(4447,1),(8191,1),(8863,1),(9007,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr4447 | exact pr8191 | exact pr8863 | exact pr9007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_4447_8191_8863 : Empty ⟨8863,147202237014265362053,75557863725914323419136,37830974912666198047621,false⟩ := by
  apply split _ [(487,1),(563,1),(1663,1),(4447,1),(8191,1),(8863,1)] [8893,9007] [0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr563 | exact pr1663 | exact pr4447 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191_8863_8893
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 9007 4 563 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191_8863_9007

private theorem node487_563_1663_4447_8191_8893_9007 : Empty ⟨9007,147185951751408819817,75557863725914323419136,37826789600112066692969,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(8191,1),(8893,1),(9007,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr8191 | exact pr8893 | exact pr9007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_4447_8191_8893 : Empty ⟨8893,9200143314759982853,4722366482869645213696,2364436831893315593221,false⟩ := by
  apply split _ [(277,1),(487,1),(563,1),(1663,1),(8191,1),(8893,1)] [9007] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr563 | exact pr1663 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 9007 4 563 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191_8893_9007

private theorem node487_563_1663_4447_8191_9007 : Empty ⟨9007,73601251258126056643,37778931862957161709568,18915521573338396557251,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(4447,1),(8191,1),(9007,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr4447 | exact pr8191 | exact pr9007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_1663_4447_8191 : Empty ⟨8191,4600588926204615287,2361183241434822606848,1182351354034586128759,false⟩ := by
  apply split _ [(277,1),(487,1),(563,1),(1663,1),(4447,1),(8191,1)] [8863,8893,9007] [0,0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr563 | exact pr1663 | exact pr4447 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191_8863
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191_8893
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 9007 4 563 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191_9007

private theorem node487_563_1663_4447 : Empty ⟨4447,561663890392457,288230376151711744,144347619830861449,false⟩ := by
  apply split _ [(277,1),(487,1),(563,1),(1663,1),(4447,1)] [8191] [0,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr563 | exact pr1663 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_563_1663_4447_8191

private theorem node487_563_1663 : Empty ⟨1663,17555943504509,9007199254740992,4511877480658813,false⟩ := by
  apply split _ [(139,1),(277,1),(487,1),(563,1),(1663,1)] [2251,4447] [23,3,5,3,0,3,3,5,5,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr487 | exact pr563 | exact pr1663) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 2251 2 563 (by decide) (by decide)]
    exact @node487_563_1663_2251
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_563_1663_4447

private theorem node487_563_2251_3613 : Empty ⟨3613,1097115085837,562949953421312,281958577060109,false⟩ := by
  apply split _ [(277,1),(487,1),(2251,1),(3613,1)] [] [3,7,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr2251 | exact pr3613) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_2251_4447 : Empty ⟨4447,17554752346339,9007199254740992,4511571353009123,false⟩ := by
  apply split _ [(13,1),(277,1),(487,1),(2251,1),(4447,1)] [] [7,3,5,19] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr277 | exact pr487 | exact pr2251 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_2251 : Empty ⟨2251,548709371743,281474976710656,141018308537951,false⟩ := by
  apply split _ [(139,1),(13,1),(277,1),(487,1),(2251,1)] [3613,4447] [3,7,5,3,3,5,0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr13 | exact pr277 | exact pr487 | exact pr2251) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3613 1 1807 (by decide) (by decide)]
    exact @node487_563_2251_3613
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_563_2251_4447

private theorem node487_563_3613 : Empty ⟨3613,274400618981,140737488355328,70520959078117,false⟩ := by
  apply split _ [(277,1),(487,1),(563,1),(3613,1)] [] [3,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr563 | exact pr3613) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563_4447 : Empty ⟨4447,4390637748107,2251799813685248,1128393901263499,false⟩ := by
  apply split _ [(13,1),(277,1),(487,1),(563,1),(4447,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr277 | exact pr487 | exact pr563 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_563 : Empty ⟨563,137238283559,70368744177664,35270238874663,false⟩ := by
  apply split _ [(139,1),(13,1),(277,1),(487,1),(563,1)] [1663,2251,3613,4447] [3,23,3,3,0,3,7,3,5,3,5,3,3,0,3,11,3,0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr13 | exact pr277 | exact pr487 | exact pr563) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1663 7 13 (by decide) (by decide)]
    exact @node487_563_1663
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 2251 2 563 (by decide) (by decide)]
    exact @node487_563_2251
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3613 1 1807 (by decide) (by decide)]
    exact @node487_563_3613
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_563_4447

private theorem node487_751_1663_1667_6007_8191_8863 : Empty ⟨8863,588751623131247247037,302231454903657293676544,151309167144730542488509,false⟩ := by
  apply split _ [(487,1),(1663,1),(1667,1),(6007,1),(8191,1),(8863,1)] [] [41] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr1667 | exact pr6007 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_1667_6007_8191 : Empty ⟨8191,18400564098765145823,9444732965739290427392,4728944973382642476511,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(1667,1),(6007,1),(8191,1)] [8863] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr1667 | exact pr6007 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_1667_6007_8191_8863

private theorem node487_751_1663_1667_6007_8863 : Empty ⟨8863,71877868774416707,36893488147419103232,18472612275025093699,false⟩ := by
  apply split _ [(487,1),(1663,1),(1667,1),(6007,1),(8863,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr1667 | exact pr6007 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_1667_6007 : Empty ⟨6007,2246436832958753,1152921504606846976,577334266070399521,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(1667,1),(6007,1)] [8191,8863] [0,59,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr1667 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_751_1663_1667_6007_8191
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_1667_6007_8863

private theorem node487_751_1663_1667_8191_8863 : Empty ⟨8863,73606204256961325541,37778931862957161709568,18916794494039060664037,false⟩ := by
  apply split _ [(487,1),(751,1),(1663,1),(1667,1),(8191,1),(8863,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr751 | exact pr1663 | exact pr1667 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_1667_8191 : Empty ⟨8191,2300453410716268439,1180591620717411303424,591216526554080988823,false⟩ := by
  apply split _ [(277,1),(487,1),(751,1),(1663,1),(1667,1),(8191,1)] [8863] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr751 | exact pr1663 | exact pr1667 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_1667_8191_8863

private theorem node487_751_1663_1667 : Empty ⟨1667,280851350349929,144115188075855872,72178797039931753,false⟩ := by
  apply split _ [(277,1),(487,1),(751,1),(1663,1),(1667,1)] [6007,8191] [23,3,0,3,59,5,3,3,0,3,5,3,5,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr751 | exact pr1663 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1663_1667_6007
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_751_1663_1667_8191

private theorem node487_751_1663_3323_4447_6007_8191_8893 : Empty ⟨8893,1177590794181051548783,604462909807314587353088,302640834104530248037231,false⟩ := by
  apply split _ [(487,1),(1663,1),(3323,1),(6007,1),(8191,1),(8893,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr3323 | exact pr6007 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_3323_4447_6007_8191 : Empty ⟨8191,588861605951100442757,302231454903657293676544,151337432729432813788549,false⟩ := by
  apply split _ [(487,1),(1663,1),(3323,1),(4447,1),(6007,1),(8191,1)] [8893] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr3323 | exact pr4447 | exact pr6007 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_3323_4447_6007_8191_8893

private theorem node487_751_1663_3323_4447_6007 : Empty ⟨6007,71891296050677627,36893488147419103232,18476063085024150139,false⟩ := by
  apply split _ [(487,1),(1663,1),(3323,1),(4447,1),(6007,1)] [8191] [0,3,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr3323 | exact pr4447 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_751_1663_3323_4447_6007_8191

private theorem node487_751_1663_3323_4447 : Empty ⟨4447,8987907996347411,4611686018427387904,2309892355061284627,false⟩ := by
  apply split _ [(487,1),(751,1),(1663,1),(3323,1),(4447,1)] [6007] [3,3,0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr751 | exact pr1663 | exact pr3323 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1663_3323_4447_6007

private theorem node487_751_1663_3323_6007 : Empty ⟨6007,2247108196771799,1152921504606846976,577506806570352343,false⟩ := by
  apply split _ [(139,1),(487,1),(1663,1),(3323,1),(6007,1)] [] [3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr487 | exact pr1663 | exact pr3323 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_3323 : Empty ⟨3323,280935284797007,144115188075855872,72200368192830799,false⟩ := by
  apply split _ [(139,1),(487,1),(751,1),(1663,1),(3323,1)] [4447,6007] [3,3,5,3,0,5,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr487 | exact pr751 | exact pr1663 | exact pr3323) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_751_1663_3323_4447
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1663_3323_6007

private theorem node487_751_1663_4447_5843_6007 : Empty ⟨6007,71900625076718297,36893488147419103232,18478460644716602329,false⟩ := by
  apply split _ [(277,1),(1663,1),(4447,1),(5843,1),(6007,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr1663 | exact pr4447 | exact pr5843 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_5843 : Empty ⟨5843,8989074318730721,4611686018427387904,2310192099913795297,false⟩ := by
  apply split _ [(277,1),(751,1),(1663,1),(4447,1),(5843,1)] [6007] [3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr751 | exact pr1663 | exact pr4447 | exact pr5843) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1663_4447_5843_6007

private theorem node487_751_1663_4447_6007_6143_8191_8863_8893 : Empty ⟨8893,19294135547343416076910589,9903520314283042199192993792,4958592835667257931766021373,false⟩ := by
  apply split _ [(487,1),(1663,1),(6007,1),(6143,1),(8191,1),(8863,1),(8893,1)] [] [3,41] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr6007 | exact pr6143 | exact pr8191 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6007_6143_8191_8863 : Empty ⟨8863,9648152567079295096595231,4951760157141521099596496896,2479575209739378839824974367,false⟩ := by
  apply split _ [(487,1),(1663,1),(4447,1),(6007,1),(6143,1),(8191,1),(8863,1)] [8893] [41,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr4447 | exact pr6007 | exact pr6143 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143_8191_8863_8893

private theorem node487_751_1663_4447_6007_6143_8191_8893 : Empty ⟨8893,603009764934460820636831,309485009821345068724781056,154973509588156430903665567,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(6007,1),(6143,1),(8191,1),(8893,1)] [] [41] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr6007 | exact pr6143 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6007_6143_8191 : Empty ⟨8191,301538786086084253836949,154742504910672534362390528,77495468024123653236095893,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(4447,1),(6007,1),(6143,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr4447 | exact pr6007 | exact pr6143 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143_8191_8863
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143_8191_8893

private theorem node487_751_1663_4447_6007_6143_8863_8893 : Empty ⟨8893,2355528695805569048579,1208925819614629174706176,605370874822031245484803,false⟩ := by
  apply split _ [(487,1),(1663,1),(6007,1),(6143,1),(8863,1),(8893,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr6007 | exact pr6143 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6007_6143_8863 : Empty ⟨8863,1177896785139701513441,604462909807314587353088,302719473780903288954337,false⟩ := by
  apply split _ [(487,1),(1663,1),(4447,1),(6007,1),(6143,1),(8863,1)] [8893] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr1663 | exact pr4447 | exact pr6007 | exact pr6143 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143_8863_8893

private theorem node487_751_1663_4447_6007_6143_8893 : Empty ⟨8893,73618577088812211041,37778931862957161709568,18919974311824738237537,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(6007,1),(6143,1),(8893,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr6007 | exact pr6143 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6007_6143 : Empty ⟨6143,36813427675019442539,18889465931478580854784,9461050912479996732523,false⟩ := by
  apply split _ [(277,1),(487,1),(1663,1),(4447,1),(6007,1),(6143,1)] [8191,8863,8893] [0,0,3,3,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr1663 | exact pr4447 | exact pr6007 | exact pr6143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143_8191
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143_8863
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143_8893

private theorem node487_751_1663_4447_6007_8191_8863_8893 : Empty ⟨8893,9422498232464634255369,4835703278458516698824704,2421582045743411003629833,false⟩ := by
  apply split _ [(3,1),(487,1),(1663,1),(6007,1),(8191,1),(8863,1),(8893,1)] [] [11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr487 | exact pr1663 | exact pr6007 | exact pr8191 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6007_8191_8863 : Empty ⟨8863,4711778886739033906851,2417851639229258349412352,1210927173891931714060707,false⟩ := by
  apply split _ [(3,1),(487,1),(1663,1),(4447,1),(6007,1),(8191,1),(8863,1)] [8893] [0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr487 | exact pr1663 | exact pr4447 | exact pr6007 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_8191_8863_8893

private theorem node487_751_1663_4447_6007_8191_8893 : Empty ⟨8893,294486292496073980451,151115727451828646838272,75682977171491012975907,false⟩ := by
  apply split _ [(3,1),(277,1),(487,1),(1663,1),(6007,1),(8191,1),(8893,1)] [] [11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr277 | exact pr487 | exact pr1663 | exact pr6007 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6007_8191 : Empty ⟨8191,147259703444286628929,75557863725914323419136,37845743785181663634753,false⟩ := by
  apply split _ [(3,1),(277,1),(487,1),(1663,1),(4447,1),(6007,1),(8191,1)] [8863,8893] [0,0,11] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr277 | exact pr487 | exact pr1663 | exact pr4447 | exact pr6007 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_8191_8863
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_8191_8893

private theorem node487_751_1663_4447_6007 : Empty ⟨6007,17978232626576319,9223372036854775808,4620405785030113983,false⟩ := by
  apply split _ [(3,1),(277,1),(487,1),(1663,1),(4447,1),(6007,1)] [6143,8191] [0,3,3,0,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr277 | exact pr487 | exact pr1663 | exact pr4447 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_6143
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007_8191

private theorem node487_751_1663_4447_6143_8191_8863_8893 : Empty ⟨8893,2412168436166956130141477,1237940039285380274899124224,619927288094907725446359589,false⟩ := by
  apply split _ [(487,1),(751,1),(1663,1),(6143,1),(8191,1),(8863,1),(8893,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr751 | exact pr1663 | exact pr6143 | exact pr8191 | exact pr8863 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6143_8191_8863 : Empty ⟨8863,1206219839832953324045783,618970019642690137449562112,309998498837069004279766231,false⟩ := by
  apply split _ [(487,1),(751,1),(1663,1),(4447,1),(6143,1),(8191,1),(8863,1)] [8893] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr751 | exact pr1663 | exact pr4447 | exact pr6143 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6143_8191_8863_8893

private theorem node487_751_1663_4447_6143_8191_8893 : Empty ⟨8893,75388768680835704394583,38685626227668133590597632,19374913550974776029407831,false⟩ := by
  apply split _ [(277,1),(487,1),(751,1),(1663,1),(6143,1),(8191,1),(8893,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr751 | exact pr1663 | exact pr6143 | exact pr8191 | exact pr8893) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_4447_6143_8191 : Empty ⟨8191,37698622998276889400957,19342813113834066795298816,9688546110557160576045949,false⟩ := by
  apply split _ [(277,1),(487,1),(751,1),(1663,1),(4447,1),(6143,1),(8191,1)] [8863,8893] [0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr751 | exact pr1663 | exact pr4447 | exact pr6143 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_4447_6143_8191_8863
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8893 1 4447 (by decide) (by decide)]
    exact @node487_751_1663_4447_6143_8191_8893

private theorem node487_751_1663_4447_6143 : Empty ⟨6143,4602444512059197827,2361183241434822606848,1182828239599213841539,false⟩ := by
  apply split _ [(277,1),(487,1),(751,1),(1663,1),(4447,1),(6143,1)] [8191] [0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr277 | exact pr487 | exact pr751 | exact pr1663 | exact pr4447 | exact pr6143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_751_1663_4447_6143_8191

private theorem node487_751_1663_4447 : Empty ⟨4447,2247653188373367,1152921504606846976,577646869411955319,false⟩ := by
  apply split _ [(3,1),(277,1),(487,1),(751,1),(1663,1),(4447,1)] [5843,6007,6143] [3,0,3,0,5,0,17] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr277 | exact pr487 | exact pr751 | exact pr1663 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @node487_751_1663_4447_5843
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1663_4447_6007
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @node487_751_1663_4447_6143

private theorem node487_751_1663_5843_6007 : Empty ⟨6007,2247399794392589,1152921504606846976,577581747158895373,false⟩ := by
  apply split _ [(139,1),(277,1),(1663,1),(5843,1),(6007,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr1663 | exact pr5843 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_5843 : Empty ⟨5843,280971740567477,144115188075855872,72209737325841589,false⟩ := by
  apply split _ [(139,1),(277,1),(751,1),(1663,1),(5843,1)] [6007] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr751 | exact pr1663 | exact pr5843) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1663_5843_6007

private theorem node487_751_1663_6007_6143_8191_8863 : Empty ⟨8863,301572567309202162902347,154742504910672534362390528,77504149798464955865903179,false⟩ := by
  apply split _ [(139,1),(487,1),(1663,1),(6007,1),(6143,1),(8191,1),(8863,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr487 | exact pr1663 | exact pr6007 | exact pr6143 | exact pr8191 | exact pr8863) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663_6007_6143_8191 : Empty ⟨8191,9425206041368498152313,4835703278458516698824704,2422277952631704025144441,false⟩ := by
  apply split _ [(139,1),(277,1),(487,1),(1663,1),(6007,1),(6143,1),(8191,1)] [8863] [0,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr487 | exact pr1663 | exact pr6007 | exact pr6143 | exact pr8191) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8863 5 277 (by decide) (by decide)]
    exact @node487_751_1663_6007_6143_8191_8863

private theorem node487_751_1663_6007_6143 : Empty ⟨6143,1150678310507691143,590295810358705651712,295724325800476623751,false⟩ := by
  apply split _ [(139,1),(277,1),(487,1),(1663,1),(6007,1),(6143,1)] [8191] [0,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr487 | exact pr1663 | exact pr6007 | exact pr6143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 8191 13 1 (by decide) (by decide)]
    exact @node487_751_1663_6007_6143_8191

private theorem node487_751_1663_6007 : Empty ⟨6007,561946106385003,288230376151711744,144420149340945771,false⟩ := by
  apply split _ [(3,1),(139,1),(277,1),(487,1),(1663,1),(6007,1)] [6143] [3,0,17,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr277 | exact pr487 | exact pr1663 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @node487_751_1663_6007_6143

private theorem node487_751_1663_6143 : Empty ⟨6143,143858733342979199,73786976294838206464,36971694469145654143,false⟩ := by
  apply split _ [(139,1),(277,1),(487,1),(751,1),(1663,1),(6143,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr277 | exact pr487 | exact pr751 | exact pr1663 | exact pr6143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1663 : Empty ⟨1663,70254956866179,36028797018963968,18055523914608003,false⟩ := by
  apply split _ [(3,1),(139,1),(277,1),(487,1),(751,1),(1663,1)] [1667,3323,4447,5843,6007,6143] [23,3,5,3,3,0,3,5,5,3,3,0,37,0,5,23,0,0,17,0,5,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr277 | exact pr487 | exact pr751 | exact pr1663) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node487_751_1663_1667
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @node487_751_1663_3323
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_751_1663_4447
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @node487_751_1663_5843
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1663_6007
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @node487_751_1663_6143

private theorem node487_751_1667_6007 : Empty ⟨6007,17560841147603,9007199254740992,4513136174933971,false⟩ := by
  apply split _ [(13,1),(277,1),(487,1),(1667,1),(6007,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr277 | exact pr487 | exact pr1667 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_1667 : Empty ⟨1667,2195470567979,1125899906842624,564235935970603,false⟩ := by
  apply split _ [(13,1),(277,1),(487,1),(751,1),(1667,1)] [6007] [23,3,3,3,0,3,5,5,3,3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr277 | exact pr487 | exact pr751 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_1667_6007

private theorem node487_751_3323_3613 : Empty ⟨3613,4391038056263,2251799813685248,1128496780459591,false⟩ := by
  apply split _ [(487,1),(751,1),(3323,1),(3613,1)] [] [3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> first | exact pr487 | exact pr751 | exact pr3323 | exact pr3613) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_3323_4447 : Empty ⟨4447,70260254932361,36028797018963968,18056885517616777,false⟩ := by
  apply split _ [(13,1),(487,1),(751,1),(3323,1),(4447,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr487 | exact pr751 | exact pr3323 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_3323 : Empty ⟨3323,2196126700157,1125899906842624,564404561940349,false⟩ := by
  apply split _ [(139,1),(13,1),(487,1),(751,1),(3323,1)] [3613,4447] [3,5,3,0,0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr13 | exact pr487 | exact pr751 | exact pr3323) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3613 1 1807 (by decide) (by decide)]
    exact @node487_751_3323_3613
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_751_3323_4447

private theorem node487_751_3613 : Empty ⟨3613,1098089866011,562949953421312,282209095564827,false⟩ := by
  apply split _ [(3,1),(277,1),(487,1),(751,1),(3613,1)] [] [3,5,3,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr277 | exact pr487 | exact pr751 | exact pr3613) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_4447_5843 : Empty ⟨5843,70269372305171,36028797018963968,18059228682428947,false⟩ := by
  apply split _ [(13,1),(277,1),(751,1),(4447,1),(5843,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr277 | exact pr751 | exact pr4447 | exact pr5843) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_4447_6007_6143 : Empty ⟨6143,287777847128835089,147573952589676412928,73958906712110617873,false⟩ := by
  apply split _ [(13,1),(277,1),(487,1),(4447,1),(6007,1),(6143,1)] [] [5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr277 | exact pr487 | exact pr4447 | exact pr6007 | exact pr6143) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_751_4447_6007 : Empty ⟨6007,140539401169869,72057594037927936,36118626100656333,false⟩ := by
  apply split _ [(3,1),(13,1),(277,1),(487,1),(4447,1),(6007,1)] [6143] [0] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr13 | exact pr277 | exact pr487 | exact pr4447 | exact pr6007) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6143 11 3 (by decide) (by decide)]
    exact @node487_751_4447_6007_6143

private theorem node487_751_4447 : Empty ⟨4447,17570349638517,9007199254740992,4515579857098869,false⟩ := by
  apply split _ [(3,1),(13,1),(277,1),(487,1),(751,1),(4447,1)] [5843,6007] [0,5,0,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr13 | exact pr277 | exact pr487 | exact pr751 | exact pr4447) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 5843 2 1461 (by decide) (by decide)]
    exact @node487_751_4447_5843
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 6007 3 751 (by decide) (by decide)]
    exact @node487_751_4447_6007

private theorem node487_751 : Empty ⟨751,549196896729,281474976710656,141143602459353,false⟩ := by
  apply split _ [(3,1),(139,1),(13,1),(277,1),(487,1),(751,1)] [1663,1667,3323,3613,4447] [3,23,3,19,3,7,3,5,3,5,3,3,0,3,11,3,0,0,13,5,37,5,23,11,0,29,5,7,7,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr13 | exact pr277 | exact pr487 | exact pr751) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1663 7 13 (by decide) (by decide)]
    exact @node487_751_1663
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node487_751_1667
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @node487_751_3323
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3613 1 1807 (by decide) (by decide)]
    exact @node487_751_3613
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
    exact @node487_751_4447

private theorem node487_1663_1667 : Empty ⟨1667,17576582511913,9007199254740992,4517181705561641,false⟩ := by
  apply split _ [(47,1),(277,1),(487,1),(1663,1),(1667,1)] [] [23,3,3,5,3,5,5,3,31] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr47 | exact pr277 | exact pr487 | exact pr1663 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_1663_3323 : Empty ⟨3323,17581835400079,9007199254740992,4518531697820303,false⟩ := by
  apply split _ [(139,1),(47,1),(487,1),(1663,1),(3323,1)] [] [3,5,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr47 | exact pr487 | exact pr1663 | exact pr3323) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_1663 : Empty ⟨1663,4396781588163,2251799813685248,1129972868157891,false⟩ := by
  apply split _ [(3,1),(139,1),(47,1),(277,1),(487,1),(1663,1)] [1667,3323] [23,3,5,3,5,5,3,31,3,37,23,0,5,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr47 | exact pr277 | exact pr487 | exact pr1663) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node487_1663_1667
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @node487_1663_3323

private theorem node487_1667 : Empty ⟨1667,137399622763,70368744177664,35311703050091,false⟩ := by
  apply split _ [(13,1),(47,1),(277,1),(487,1),(1667,1)] [] [23,3,3,5,31,3,7] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13 | exact pr47 | exact pr277 | exact pr487 | exact pr1667) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_3323 : Empty ⟨3323,137440685629,70368744177664,35322256206653,false⟩ := by
  apply split _ [(139,1),(13,1),(47,1),(487,1),(3323,1)] [] [3] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr139 | exact pr13 | exact pr47 | exact pr487 | exact pr3323) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487_3613 : Empty ⟨3613,68722002267,35184372088832,17661554582619,false⟩ := by
  apply split _ [(3,1),(47,1),(277,1),(487,1),(3613,1)] [] [] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr47 | exact pr277 | exact pr487 | exact pr3613) (by decide +kernel) (by decide +kernel)
  intro q h
  simp at h

private theorem node487 : Empty ⟨487,34370511513,17592186044416,8833221458841,false⟩ := by
  apply split _ [(3,1),(139,1),(13,1),(47,1),(277,1),(487,1)] [563,751,1663,1667,3323,3613] [7,3,23,7,3,7,3,5,0,3,31,3,0,3,3,7,3,11,3,0,13,5,37,23,11,0,0,7,5,7,29,5,5,7,0,5] (by decide +kernel) (by intro e h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3 | exact pr139 | exact pr13 | exact pr47 | exact pr277 | exact pr487) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 563 2 141 (by decide) (by decide)]
    exact @node487_563
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 751 4 47 (by decide) (by decide)]
    exact @node487_751
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1663 7 13 (by decide) (by decide)]
    exact @node487_1663
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 1667 2 417 (by decide) (by decide)]
    exact @node487_1667
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3323 2 831 (by decide) (by decide)]
    exact @node487_3323
  · rw [Core3139HeightTwoLeaves.take_by_shift _ 3613 1 1807 (by decide) (by decide)]
    exact @node487_3613
theorem exclude3_487 : Empty (after row.state [7,13,47,61,277,487]) := by
  have eq : after row.state [7,13,47,61,277,487] = ⟨487,34370511513,17592186044416,8833221458841,false⟩ := by decide +kernel
  rw [eq]
  exact @node487

#print axioms exclude3_487
end Core3139LeafH3
