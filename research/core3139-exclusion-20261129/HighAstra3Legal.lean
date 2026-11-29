import HighAstra3Restore
import LeafH2Step
namespace Core3139HighClosure.Next.Legal
open Core3139Prefix Core3139LowFrontier Core3139HighFactors
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option Elab.async false
private theorem legal_append_one (F : Finset ℕ) (s : State) (p : List ℕ) (q : ℕ)
    (par : legal F s p = true) (child : legalStep F (after s p) q = true) :
    legal F s (p++[q]) = true := by
  induction p generalizing s with
  | nil => simpa [legal,after] using child
  | cons r p ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp par
    exact Bool.and_eq_true_iff.mpr ⟨head,ih _ tail child⟩

private theorem step (F : Finset ℕ) (s : State) (q b d : ℕ)
    (pr : q.Prime) (hd : ¬2∣d) (form : q+1=2^b*d)
    (h : 0<s.stock ∧ 0<s.den ∧ s.stock∣s.den ∧ q≠2 ∧ q≠3 ∧ ¬q∣s.stock ∧ q∉F ∧ s.previous<q ∧ d∣s.stock ∧ d≤q) :
    legalStep F s q = true := by
  have ident : oddShift q = d := by
    change ordCompl[2] (q+1)=d
    rw [form,Nat.ordCompl_pow_mul_of_not_dvd b Nat.prime_two hd]
  obtain ⟨hs,hn,hsn,h2,h3,hns,hF,hp,dvd,le⟩ := h
  unfold legalStep
  apply decide_eq_true
  rw [ident,Core3139HeightTwoLeaves.take_by_shift s q b d form hd]
  refine ⟨hs,hn,hsn,pr,h2,h3,hns,hF,hp,dvd,le,?_⟩
  have dd := dvd.trans hsn
  have dpos : 0<d := by contrapose! hd; simp [Nat.eq_zero_of_le_zero hd]
  have hquot : 0<s.den/d := Nat.div_pos (Nat.le_of_dvd hn dd) dpos
  have hdq : (0:ℚ)<(s.den/d : ℕ) := by exact_mod_cast hquot
  have hqq : (0:ℚ)<q := by exact_mod_cast pr.pos
  have hdd : (0:ℚ)<s.den := by exact_mod_cast hn
  have he : ((s.den/d : ℕ):ℚ)*d=s.den := by exact_mod_cast Nat.div_mul_cancel dd
  have hx : (q:ℚ)+1=(2:ℚ)^b*d := by exact_mod_cast form
  dsimp only
  push_cast
  field_simp
  rw [←he,hx]
  ring

theorem stF : after (start false) [] = (⟨1,48515031,67108864,48515031,false⟩ : State) := by
  rfl
theorem okF : legal (Core3139HighFactors.forbidden false) (start false) [] = true := by
  rfl
theorem stF7 : after (start false) [7] = (⟨7,339605217,536870912,339605217,false⟩ : State) := by
  change take (after (start false) []) 7 = _
  rw [stF,Core3139HeightTwoLeaves.take_by_shift _ 7 3 1 (by decide) (by decide)]
  rfl
theorem okF7 : legal (Core3139HighFactors.forbidden false) (start false) [7] = true := by
  apply legal_append_one _ _ [] 7 okF
  rw [stF]
  apply step _ _ 7 3 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11 : after (start false) [7,11] = (⟨11,1245219129,2147483648,1245219129,false⟩ : State) := by
  change take (after (start false) [7]) 11 = _
  rw [stF7,Core3139HeightTwoLeaves.take_by_shift _ 11 2 3 (by decide) (by decide)]
  rfl
theorem okF7_11 : legal (Core3139HighFactors.forbidden false) (start false) [7,11] = true := by
  apply legal_append_one _ _ [7] 11 okF7
  rw [stF7]
  apply step _ _ 11 2 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13 : after (start false) [7,11,13] = (⟨13,2312549811,4294967296,2312549811,false⟩ : State) := by
  change take (after (start false) [7,11]) 13 = _
  rw [stF7_11,Core3139HeightTwoLeaves.take_by_shift _ 13 1 7 (by decide) (by decide)]
  rfl
theorem okF7_11_13 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13] = true := by
  apply legal_append_one _ _ [7,11] 13 okF7_11
  rw [stF7_11]
  apply step _ _ 13 1 7 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_17 : after (start false) [7,11,13,17] = (⟨17,4368149643,8589934592,4368149643,false⟩ : State) := by
  change take (after (start false) [7,11,13]) 17 = _
  rw [stF7_11_13,Core3139HeightTwoLeaves.take_by_shift _ 17 1 9 (by decide) (by decide)]
  rfl
theorem okF7_11_13_17 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,17] = true := by
  apply legal_append_one _ _ [7,11,13] 17 okF7_11_13
  rw [stF7_11_13]
  apply step _ _ 17 1 9 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_43 : after (start false) [7,11,13,43] = (⟨43,9039967443,17179869184,9039967443,false⟩ : State) := by
  change take (after (start false) [7,11,13]) 43 = _
  rw [stF7_11_13,Core3139HeightTwoLeaves.take_by_shift _ 43 2 11 (by decide) (by decide)]
  rfl
theorem okF7_11_13_43 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,43] = true := by
  apply legal_append_one _ _ [7,11,13] 43 okF7_11_13
  rw [stF7_11_13]
  apply step _ _ 43 2 11 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_17_67 : after (start false) [7,11,13,17,67] = (⟨67,17215648593,34359738368,17215648593,false⟩ : State) := by
  change take (after (start false) [7,11,13,17]) 67 = _
  rw [stF7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 67 2 17 (by decide) (by decide)]
  rfl
theorem okF7_11_13_17_67 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,17,67] = true := by
  apply legal_append_one _ _ [7,11,13,17] 67 okF7_11_13_17
  rw [stF7_11_13_17]
  apply step _ _ 67 2 17 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_17_103 : after (start false) [7,11,13,17,103] = (⟨103,34609185633,68719476736,34609185633,false⟩ : State) := by
  change take (after (start false) [7,11,13,17]) 103 = _
  rw [stF7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 103 3 13 (by decide) (by decide)]
  rfl
theorem okF7_11_13_17_103 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,17,103] = true := by
  apply legal_append_one _ _ [7,11,13,17] 103 okF7_11_13_17
  rw [stF7_11_13_17]
  apply step _ _ 103 3 13 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_17_127 : after (start false) [7,11,13,17,127] = (⟨127,554755004661,1099511627776,554755004661,false⟩ : State) := by
  change take (after (start false) [7,11,13,17]) 127 = _
  rw [stF7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 127 7 1 (by decide) (by decide)]
  rfl
theorem okF7_11_13_17_127 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,17,127] = true := by
  apply legal_append_one _ _ [7,11,13,17] 127 okF7_11_13_17
  rw [stF7_11_13_17]
  apply step _ _ 127 7 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_43_47 : after (start false) [7,11,13,43,47] = (⟨47,141626156607,274877906944,141626156607,false⟩ : State) := by
  change take (after (start false) [7,11,13,43]) 47 = _
  rw [stF7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 47 4 3 (by decide) (by decide)]
  rfl
theorem okF7_11_13_43_47 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,43,47] = true := by
  apply legal_append_one _ _ [7,11,13,43] 47 okF7_11_13_43
  rw [stF7_11_13_43]
  apply step _ _ 47 4 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_43_71 : after (start false) [7,11,13,43,71] = (⟨71,71315298717,137438953472,71315298717,false⟩ : State) := by
  change take (after (start false) [7,11,13,43]) 71 = _
  rw [stF7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 71 3 9 (by decide) (by decide)]
  rfl
theorem okF7_11_13_43_71 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,43,71] = true := by
  apply legal_append_one _ _ [7,11,13,43] 71 okF7_11_13_43
  rw [stF7_11_13_43]
  apply step _ _ 71 3 9 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_43_103 : after (start false) [7,11,13,43,103] = (⟨103,71624357433,137438953472,71624357433,false⟩ : State) := by
  change take (after (start false) [7,11,13,43]) 103 = _
  rw [stF7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 103 3 13 (by decide) (by decide)]
  rfl
theorem okF7_11_13_43_103 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,43,103] = true := by
  apply legal_append_one _ _ [7,11,13,43] 103 okF7_11_13_43
  rw [stF7_11_13_43]
  apply step _ _ 103 3 13 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_43_127 : after (start false) [7,11,13,43,127] = (⟨127,1148075865261,2199023255552,1148075865261,false⟩ : State) := by
  change take (after (start false) [7,11,13,43]) 127 = _
  rw [stF7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 127 7 1 (by decide) (by decide)]
  rfl
theorem okF7_11_13_43_127 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,43,127] = true := by
  apply legal_append_one _ _ [7,11,13,43] 127 okF7_11_13_43
  rw [stF7_11_13_43]
  apply step _ _ 127 7 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_43_47_103 : after (start false) [7,11,13,43,47,103] = (⟨103,1122114933117,2199023255552,1122114933117,false⟩ : State) := by
  change take (after (start false) [7,11,13,43,47]) 103 = _
  rw [stF7_11_13_43_47,Core3139HeightTwoLeaves.take_by_shift _ 103 3 13 (by decide) (by decide)]
  rfl
theorem okF7_11_13_43_47_103 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,43,47,103] = true := by
  apply legal_append_one _ _ [7,11,13,43,47] 103 okF7_11_13_43_47
  rw [stF7_11_13_43_47]
  apply step _ _ 103 3 13 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stF7_11_13_43_47_103_127 : after (start false) [7,11,13,43,47,103,127] = (⟨127,142508596505859,281474976710656,142508596505859,false⟩ : State) := by
  change take (after (start false) [7,11,13,43,47,103]) 127 = _
  rw [stF7_11_13_43_47_103,Core3139HeightTwoLeaves.take_by_shift _ 127 7 1 (by decide) (by decide)]
  rfl
theorem okF7_11_13_43_47_103_127 : legal (Core3139HighFactors.forbidden false) (start false) [7,11,13,43,47,103,127] = true := by
  apply legal_append_one _ _ [7,11,13,43,47,103] 127 okF7_11_13_43_47_103
  rw [stF7_11_13_43_47_103]
  apply step _ _ 127 7 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT : after (start true) [] = (⟨1,95465061,134217728,95465061,false⟩ : State) := by
  rfl
theorem okT : legal (Core3139HighFactors.forbidden true) (start true) [] = true := by
  rfl
theorem stT7 : after (start true) [7] = (⟨7,668255427,1073741824,668255427,false⟩ : State) := by
  change take (after (start true) []) 7 = _
  rw [stT,Core3139HeightTwoLeaves.take_by_shift _ 7 3 1 (by decide) (by decide)]
  rfl
theorem okT7 : legal (Core3139HighFactors.forbidden true) (start true) [7] = true := by
  apply legal_append_one _ _ [] 7 okT
  rw [stT]
  apply step _ _ 7 3 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11 : after (start true) [7,11] = (⟨11,2450269899,4294967296,2450269899,false⟩ : State) := by
  change take (after (start true) [7]) 11 = _
  rw [stT7,Core3139HeightTwoLeaves.take_by_shift _ 11 2 3 (by decide) (by decide)]
  rfl
theorem okT7_11 : legal (Core3139HighFactors.forbidden true) (start true) [7,11] = true := by
  apply legal_append_one _ _ [7] 11 okT7
  rw [stT7]
  apply step _ _ 11 2 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13 : after (start true) [7,11,13] = (⟨13,4550501241,8589934592,4550501241,false⟩ : State) := by
  change take (after (start true) [7,11]) 13 = _
  rw [stT7_11,Core3139HeightTwoLeaves.take_by_shift _ 13 1 7 (by decide) (by decide)]
  rfl
theorem okT7_11_13 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13] = true := by
  apply legal_append_one _ _ [7,11] 13 okT7_11
  rw [stT7_11]
  apply step _ _ 13 1 7 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17 : after (start true) [7,11,13,17] = (⟨17,8595391233,17179869184,8595391233,false⟩ : State) := by
  change take (after (start true) [7,11,13]) 17 = _
  rw [stT7_11_13,Core3139HeightTwoLeaves.take_by_shift _ 17 1 9 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17] = true := by
  apply legal_append_one _ _ [7,11,13] 17 okT7_11_13
  rw [stT7_11_13]
  apply step _ _ 17 1 9 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_43 : after (start true) [7,11,13,43] = (⟨43,17788323033,34359738368,17788323033,false⟩ : State) := by
  change take (after (start true) [7,11,13]) 43 = _
  rw [stT7_11_13,Core3139HeightTwoLeaves.take_by_shift _ 43 2 11 (by decide) (by decide)]
  rfl
theorem okT7_11_13_43 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,43] = true := by
  apply legal_append_one _ _ [7,11,13] 43 okT7_11_13
  rw [stT7_11_13]
  apply step _ _ 43 2 11 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17_1663 : after (start true) [7,11,13,17,1663] = (⟨1663,1099548893883,2199023255552,1099548893883,false⟩ : State) := by
  change take (after (start true) [7,11,13,17]) 1663 = _
  rw [stT7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 1663 7 13 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17_1663 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17,1663] = true := by
  apply legal_append_one _ _ [7,11,13,17] 1663 okT7_11_13_17
  rw [stT7_11_13_17]
  apply step _ _ 1663 7 13 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17_1951 : after (start true) [7,11,13,17,1951] = (⟨1951,274911611403,549755813888,274911611403,false⟩ : State) := by
  change take (after (start true) [7,11,13,17]) 1951 = _
  rw [stT7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 1951 5 61 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17_1951 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17,1951] = true := by
  apply legal_append_one _ _ [7,11,13,17] 1951 okT7_11_13_17
  rw [stT7_11_13_17]
  apply step _ _ 1951 5 61 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17_2287 : after (start true) [7,11,13,17,2287] = (⟨2287,137466152097,274877906944,137466152097,false⟩ : State) := by
  change take (after (start true) [7,11,13,17]) 2287 = _
  rw [stT7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 2287 4 143 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17_2287 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17,2287] = true := by
  apply legal_append_one _ _ [7,11,13,17] 2287 okT7_11_13_17
  rw [stT7_11_13_17]
  apply step _ _ 2287 4 143 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17_2683 : after (start true) [7,11,13,17,2683] = (⟨2683,34368755109,68719476736,34368755109,false⟩ : State) := by
  change take (after (start true) [7,11,13,17]) 2683 = _
  rw [stT7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 2683 2 671 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17_2683 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17,2683] = true := by
  apply legal_append_one _ _ [7,11,13,17] 2683 okT7_11_13_17
  rw [stT7_11_13_17]
  apply step _ _ 2683 2 671 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17_3613 : after (start true) [7,11,13,17,3613] = (⟨3613,17186025747,34359738368,17186025747,false⟩ : State) := by
  change take (after (start true) [7,11,13,17]) 3613 = _
  rw [stT7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 3613 1 1807 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17_3613 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17,3613] = true := by
  apply legal_append_one _ _ [7,11,13,17] 3613 okT7_11_13_17
  rw [stT7_11_13_17]
  apply step _ _ 3613 1 1807 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17_4447 : after (start true) [7,11,13,17,4447] = (⟨4447,274990682109,549755813888,274990682109,false⟩ : State) := by
  change take (after (start true) [7,11,13,17]) 4447 = _
  rw [stT7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 4447 5 139 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17_4447 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17,4447] = true := by
  apply legal_append_one _ _ [7,11,13,17] 4447 okT7_11_13_17
  rw [stT7_11_13_17]
  apply step _ _ 4447 5 139 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_17_4861 : after (start true) [7,11,13,17,4861] = (⟨4861,17187246723,34359738368,17187246723,false⟩ : State) := by
  change take (after (start true) [7,11,13,17]) 4861 = _
  rw [stT7_11_13_17,Core3139HeightTwoLeaves.take_by_shift _ 4861 1 2431 (by decide) (by decide)]
  rfl
theorem okT7_11_13_17_4861 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,17,4861] = true := by
  apply legal_append_one _ _ [7,11,13,17] 4861 okT7_11_13_17
  rw [stT7_11_13_17]
  apply step _ _ 4861 1 2431 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_43_47 : after (start true) [7,11,13,43,47] = (⟨47,278683727517,549755813888,278683727517,false⟩ : State) := by
  change take (after (start true) [7,11,13,43]) 47 = _
  rw [stT7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 47 4 3 (by decide) (by decide)]
  rfl
theorem okT7_11_13_43_47 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,43,47] = true := by
  apply legal_append_one _ _ [7,11,13,43] 47 okT7_11_13_43
  rw [stT7_11_13_43]
  apply step _ _ 47 4 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_43_71 : after (start true) [7,11,13,43,71] = (⟨71,140330103927,274877906944,140330103927,false⟩ : State) := by
  change take (after (start true) [7,11,13,43]) 71 = _
  rw [stT7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 71 3 9 (by decide) (by decide)]
  rfl
theorem okT7_11_13_43_71 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,43,71] = true := by
  apply legal_append_one _ _ [7,11,13,43] 71 okT7_11_13_43
  rw [stT7_11_13_43]
  apply step _ _ 71 3 9 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_43_103 : after (start true) [7,11,13,43,103] = (⟨103,140938251723,274877906944,140938251723,false⟩ : State) := by
  change take (after (start true) [7,11,13,43]) 103 = _
  rw [stT7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 103 3 13 (by decide) (by decide)]
  rfl
theorem okT7_11_13_43_103 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,43,103] = true := by
  apply legal_append_one _ _ [7,11,13,43] 103 okT7_11_13_43
  rw [stT7_11_13_43]
  apply step _ _ 103 3 13 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_43_127 : after (start true) [7,11,13,43,127] = (⟨127,2259117025191,4398046511104,2259117025191,false⟩ : State) := by
  change take (after (start true) [7,11,13,43]) 127 = _
  rw [stT7_11_13_43,Core3139HeightTwoLeaves.take_by_shift _ 127 7 1 (by decide) (by decide)]
  rfl
theorem okT7_11_13_43_127 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,43,127] = true := by
  apply legal_append_one _ _ [7,11,13,43] 127 okT7_11_13_43
  rw [stT7_11_13_43]
  apply step _ _ 127 7 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_43_71_103 : after (start true) [7,11,13,43,71,103] = (⟨103,1111846208037,2199023255552,1111846208037,false⟩ : State) := by
  change take (after (start true) [7,11,13,43,71]) 103 = _
  rw [stT7_11_13_43_71,Core3139HeightTwoLeaves.take_by_shift _ 103 3 13 (by decide) (by decide)]
  rfl
theorem okT7_11_13_43_71_103 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,43,71,103] = true := by
  apply legal_append_one _ _ [7,11,13,43,71] 103 okT7_11_13_43_71
  rw [stT7_11_13_43_71]
  apply step _ _ 103 3 13 (by norm_num1) (by decide) (by decide) (by decide +kernel)
theorem stT7_11_13_43_103_127 : after (start true) [7,11,13,43,103,127] = (⟨127,17899157968821,35184372088832,17899157968821,false⟩ : State) := by
  change take (after (start true) [7,11,13,43,103]) 127 = _
  rw [stT7_11_13_43_103,Core3139HeightTwoLeaves.take_by_shift _ 127 7 1 (by decide) (by decide)]
  rfl
theorem okT7_11_13_43_103_127 : legal (Core3139HighFactors.forbidden true) (start true) [7,11,13,43,103,127] = true := by
  apply legal_append_one _ _ [7,11,13,43,103] 127 okT7_11_13_43_103
  rw [stT7_11_13_43_103]
  apply step _ _ 127 7 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
end Core3139HighClosure.Next.Legal
