import H2Astra3Pack
namespace Core3139HeightTwoLeaves.Astra4Root61
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
def base : State := after Row.height2.state [7,11,13,31,61]
def root : Point := ⟨⟨61,505611249,17179869184,8595391233,false⟩,[(3,1),(139,2),(11,1),(13,1),(61,1)]⟩
theorem base_eq : base = root.state := by
  simp only [base,after]
  rw [take_by_shift _ 7 3 1 (by decide) (by decide), take_by_shift _ 11 2 3 (by decide) (by decide), take_by_shift _ 13 1 7 (by decide) (by decide), take_by_shift _ 31 5 1 (by decide) (by decide), take_by_shift _ 61 1 31 (by decide) (by decide)]
  rfl
def keep : List ℕ := [1663,1667,1951,2111,2287,2683,2927,3613,4447,6143,6343,6863,8191]
private def p1663 : Point := ⟨⟨1663,64679346699,2199023255552,1099548893883,false⟩,[(3,1),(139,2),(11,1),(61,1),(1663,1)]⟩
private def p1667 : Point := ⟨⟨1667,2021232499,68719476736,34360952483,false⟩,[(139,1),(11,1),(13,1),(61,1),(1667,1)]⟩
private def p1951 : Point := ⟨⟨1951,16171271259,549755813888,274911611403,false⟩,[(3,1),(139,2),(11,1),(13,1),(1951,1)]⟩
private def p2111 : Point := ⟨⟨2111,32343798383,1099511627776,549844572511,false⟩,[(139,2),(13,1),(61,1),(2111,1)]⟩
private def p2287 : Point := ⟨⟨2287,8086244241,274877906944,137466152097,false⟩,[(3,1),(139,2),(61,1),(2287,1)]⟩
private def p2683 : Point := ⟨⟨2683,2021691477,68719476736,34368755109,false⟩,[(3,1),(139,2),(13,1),(2683,1)]⟩
private def p2927 : Point := ⟨⟨2927,8087017081,274877906944,137479290377,false⟩,[(139,2),(11,1),(13,1),(2927,1)]⟩
private def p3613 : Point := ⟨⟨3613,1010942691,34359738368,17186025747,false⟩,[(3,1),(139,1),(11,1),(61,1),(3613,1)]⟩
private def p4447 : Point := ⟨⟨4447,16175922477,549755813888,274990682109,false⟩,[(3,1),(139,1),(11,1),(13,1),(61,1),(4447,1)]⟩
private def p6143 : Point := ⟨⟨6143,1035323300869,35184372088832,17600496114773,false⟩,[(139,2),(11,1),(13,1),(61,1),(6143,1)]⟩
private def p6343 : Point := ⟨⟨6343,4044252399,137438953472,68752290783,false⟩,[(3,1),(139,2),(11,1),(6343,1)]⟩
private def p6863 : Point := ⟨⟨6863,8088601403,274877906944,137506223851,false⟩,[(139,2),(61,1),(6863,1)]⟩
private def p8191 : Point := ⟨⟨8191,4141461740559,140737488355328,70404849589503,false⟩,[(3,1),(139,2),(11,1),(13,1),(61,1),(8191,1)]⟩
private theorem beyond : Valid (Astra3Pack.beyond root 8446) := Astra3Pack.reject _ ⟨[(8447,33),(9151,143),(9173,4587),(16103,2013),(17791,139),(19031,2379),(21683,5421),(26687,417),(31231,61),(33791,33),(36607,143),(42943,671),(50873,25437),(71167,139),(101503,793),(101747,25437),(106751,417),(128831,2013),(131071,1)],[3,7,3,0,3,0,3,11,3,79,3,5,3,5,3,0,7,3,5,3,229,5,3,0,3,5,0,3,0,3,127,3,23,3,233,3,0,3,0,3,31,3,29,3,5,3,53,3,3,17,3,5,3,3,3,43,3,17,3,7,11,5,23,197,421,7,59,79,5,17,67,41,5,11,31,5,0,17,269,5,0,5,0,19,17,0,7,5,0,7,5,43,7,199,5,11,0,5,0,0,0,37,0,17,5,41,0,7,5,79,7,239,5],201640,2,4398046511104,5⟩ (by decide +kernel)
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

private theorem legalSteps61 : ∀ n∈keep, legal F root.state [n] = true := by
  intro n hn
  simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 1663 7 13 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 1667 2 417 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 1951 5 61 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 2111 6 33 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 2287 4 143 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 2683 2 671 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 2927 4 183 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 3613 1 1807 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 4447 5 139 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 6143 11 3 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 6343 3 793 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 6863 4 429 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨step _ _ 8191 13 1 (by norm_num1) (by decide) (by decide) (by decide +kernel),rfl⟩
theorem root_iff : Empty base ↔ ∀ r∈keep, Empty (take base r) := by
  rw [base_eq]
  constructor
  · intro h r hr
    have legalSteps : ∀ n∈keep, legal F root.state [n] = true := legalSteps61
    exact @exclusion_at_leaf _ _ _ [r] (legalSteps r hr) (@h)
  · intro rem
    have h1663 : Valid p1663 := by
      intro _
      have eq : take root.state 1663 = p1663.state := by rw [take_by_shift _ 1663 7 13 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 1663 (by decide)
    have h1667 : Valid p1667 := by
      intro _
      have eq : take root.state 1667 = p1667.state := by rw [take_by_shift _ 1667 2 417 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 1667 (by decide)
    have h1951 : Valid p1951 := by
      intro _
      have eq : take root.state 1951 = p1951.state := by rw [take_by_shift _ 1951 5 61 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 1951 (by decide)
    have h2111 : Valid p2111 := by
      intro _
      have eq : take root.state 2111 = p2111.state := by rw [take_by_shift _ 2111 6 33 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 2111 (by decide)
    have h2287 : Valid p2287 := by
      intro _
      have eq : take root.state 2287 = p2287.state := by rw [take_by_shift _ 2287 4 143 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 2287 (by decide)
    have h2683 : Valid p2683 := by
      intro _
      have eq : take root.state 2683 = p2683.state := by rw [take_by_shift _ 2683 2 671 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 2683 (by decide)
    have h2927 : Valid p2927 := by
      intro _
      have eq : take root.state 2927 = p2927.state := by rw [take_by_shift _ 2927 4 183 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 2927 (by decide)
    have h3613 : Valid p3613 := by
      intro _
      have eq : take root.state 3613 = p3613.state := by rw [take_by_shift _ 3613 1 1807 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 3613 (by decide)
    have h4447 : Valid p4447 := by
      intro _
      have eq : take root.state 4447 = p4447.state := by rw [take_by_shift _ 4447 5 139 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 4447 (by decide)
    have h6143 : Valid p6143 := by
      intro _
      have eq : take root.state 6143 = p6143.state := by rw [take_by_shift _ 6143 11 3 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 6143 (by decide)
    have h6343 : Valid p6343 := by
      intro _
      have eq : take root.state 6343 = p6343.state := by rw [take_by_shift _ 6343 3 793 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 6343 (by decide)
    have h6863 : Valid p6863 := by
      intro _
      have eq : take root.state 6863 = p6863.state := by rw [take_by_shift _ 6863 4 429 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 6863 (by decide)
    have h8191 : Valid p8191 := by
      intro _
      have eq : take root.state 8191 = p8191.state := by rw [take_by_shift _ 8191 13 1 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 8191 (by decide)
    exact @Astra3Pack.cut root 8446 [⟨1663,7,13,p1663⟩,⟨1667,2,417,p1667⟩,⟨1951,5,61,p1951⟩,⟨2111,6,33,p2111⟩,⟨2287,4,143,p2287⟩,⟨2683,2,671,p2683⟩,⟨2927,4,183,p2927⟩,⟨3613,1,1807,p3613⟩,⟨4447,5,139,p4447⟩,⟨6143,11,3,p6143⟩,⟨6343,3,793,p6343⟩,⟨6863,4,429,p6863⟩,⟨8191,13,1,p8191⟩] [23,3,0,0,3,37,0,3,5,5,3,0,5,3,0,3,0,3,3,0,0,3,3,5,37,0,0,5,5,7,67,0,41,5,83,5,47,0,0,5,7] (by decide +kernel) beyond ⟨h1663,h1667,h1951,h2111,h2287,h2683,h2927,h3613,h4447,h6143,h6343,h6863,h8191,trivial⟩ (by decide +kernel)
#print axioms base_eq
#print axioms root_iff
end Core3139HeightTwoLeaves.Astra4Root61
