import H3NextReduction
namespace Core3139LeafH3.Reduced
open Core3139Prefix Core3139LowSeed Core3139LowFrontier Core3139ExponentCover Core3139SmallRows
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
set_option Elab.async false
private theorem extend {p : List ℕ} (hp : p ∈ height3with31Paths)
    {R : Finset ℕ} {T : ℚ} (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state p) R) :
    ∃ q, p++[q] ∈ frontier ∧ Prefix R [q] := by
  simp only [height3with31Paths,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨q,hq,pr⟩ := next0_forced lo hi M
    simp only [next0,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (exclude0_4943 lo hi (advance (path:=[4943]) (s:=after row.state prefix0) M pr)).elim
    · exact ⟨6143,by decide,pr⟩
    · exact ⟨8191,by decide,pr⟩
    · exact ⟨9887,by decide,pr⟩
    · exact ⟨11467,by decide,pr⟩
    · exact ⟨13183,by decide,pr⟩
    · exact ⟨17791,by decide,pr⟩
  · obtain ⟨q,hq,pr⟩ := next1_forced lo hi M
    simp only [next1,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨563,by decide,pr⟩
    · exact ⟨751,by decide,pr⟩
    · exact ⟨761,by decide,pr⟩
    · exact ⟨1523,by decide,pr⟩
    · exact ⟨1663,by decide,pr⟩
    · exact ⟨1667,by decide,pr⟩
    · exact ⟨1951,by decide,pr⟩
  · obtain ⟨q,hq,pr⟩ := next2_forced lo hi M
    simp only [next2,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨277,by decide,pr⟩
    · exact ⟨487,by decide,pr⟩
  · obtain ⟨q,hq,pr⟩ := next3_forced lo hi M
    simp only [next3,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨281,by decide,pr⟩
    · exact (exclude3_311 lo hi (advance (path:=[311]) (s:=after row.state prefix3) M pr)).elim
    · exact ⟨383,by decide,pr⟩
    · exact (exclude3_487 lo hi (advance (path:=[487]) (s:=after row.state prefix3) M pr)).elim
  · obtain ⟨q,hq,pr⟩ := next4_forced lo hi M
    simp only [next4,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨191,by decide,pr⟩
    · exact ⟨277,by decide,pr⟩
    · exact (cut4_281 lo hi (advance (path:=[281]) (s:=after row.state prefix4) M pr)).elim
    · exact ⟨383,by decide,pr⟩
  · obtain ⟨q,hq,pr⟩ := next5_forced lo hi M
    simp only [next5,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨277,by decide,pr⟩
    · exact ⟨283,by decide,pr⟩
  · exact (cut6_0 lo hi M).elim
  · obtain ⟨q,hq,pr⟩ := next7_forced lo hi M
    simp only [next7,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨191,by decide,pr⟩
    · exact ⟨277,by decide,pr⟩
    · exact (exclude7_383 lo hi (advance (path:=[383]) (s:=after row.state prefix7) M pr)).elim

theorem frontier_prefix {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T row.state R) :
    ∃ p ∈ frontier, Prefix R p := by
  obtain ⟨p,hp,h⟩ := height3with31_prefix lo hi M
  obtain ⟨q,hq,g⟩ := extend (p:=p) hp lo hi (advance (path:=p) M h)
  exact ⟨_,hq,prefix_append h g⟩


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

private theorem legal_prefix0 : legal row.forbidden row.state [7, 13, 47, 61, 103] = true :=
  List.all_eq_true.mp (legal_paths row) [7, 13, 47, 61, 103] (by decide)
private theorem state_prefix0 : after row.state [7, 13, 47, 61, 103] = ⟨103,17116531863,8796093022208,4398948688791,false⟩ := by decide +kernel
private theorem legal_prefix1 : legal row.forbidden row.state [7, 13, 47, 61, 127] = true :=
  List.all_eq_true.mp (legal_paths row) [7, 13, 47, 61, 127] (by decide)
private theorem state_prefix1 : after row.state [7, 13, 47, 61, 127] = ⟨127,274363049571,140737488355328,70511303739747,false⟩ := by decide +kernel
private theorem legal_prefix2 : legal row.forbidden row.state [7, 13, 47, 61, 191] = true :=
  List.all_eq_true.mp (legal_paths row) [7, 13, 47, 61, 191] (by decide)
private theorem state_prefix2 : after row.state [7, 13, 47, 61, 191] = ⟨191,137541581281,70368744177664,35348186389217,false⟩ := by decide +kernel
private theorem legal_prefix3 : legal row.forbidden row.state [7, 13, 47, 61, 277] = true :=
  List.all_eq_true.mp (legal_paths row) [7, 13, 47, 61, 277] (by decide)
private theorem state_prefix3 : after row.state [7, 13, 47, 61, 277] = ⟨277,4305135939,2199023255552,1106419936323,false⟩ := by decide +kernel
private theorem legal_prefix4 : legal row.forbidden row.state [7, 13, 47, 103, 127] = true :=
  List.all_eq_true.mp (legal_paths row) [7, 13, 47, 103, 127] (by decide)
private theorem state_prefix4 : after row.state [7, 13, 47, 103, 127] = ⟨127,1104717802371,562949953421312,283912475209347,false⟩ := by decide +kernel
private theorem legal_prefix5 : legal row.forbidden row.state [7, 13, 61, 71, 103] = true :=
  List.all_eq_true.mp (legal_paths row) [7, 13, 61, 71, 103] (by decide)
private theorem state_prefix5 : after row.state [7, 13, 61, 71, 103] = ⟨103,8618962853,4398046511104,2215073453221,false⟩ := by decide +kernel
private theorem legal_prefix7 : legal row.forbidden row.state [7, 13, 61, 103, 127] = true :=
  List.all_eq_true.mp (legal_paths row) [7, 13, 61, 103, 127] (by decide)
private theorem state_prefix7 : after row.state [7, 13, 61, 103, 127] = ⟨127,138753162549,70368744177664,35659562775093,false⟩ := by decide +kernel
private theorem legal0 : legal row.forbidden row.state [7, 13, 47, 61, 103, 6143] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 103] 6143 legal_prefix0
  rw [state_prefix0]
  apply step _ _ 6143 11 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal1 : legal row.forbidden row.state [7, 13, 47, 61, 103, 8191] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 103] 8191 legal_prefix0
  rw [state_prefix0]
  apply step _ _ 8191 13 1 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal2 : legal row.forbidden row.state [7, 13, 47, 61, 103, 9887] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 103] 9887 legal_prefix0
  rw [state_prefix0]
  apply step _ _ 9887 5 309 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal3 : legal row.forbidden row.state [7, 13, 47, 61, 103, 11467] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 103] 11467 legal_prefix0
  rw [state_prefix0]
  apply step _ _ 11467 2 2867 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal4 : legal row.forbidden row.state [7, 13, 47, 61, 103, 13183] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 103] 13183 legal_prefix0
  rw [state_prefix0]
  apply step _ _ 13183 7 103 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal5 : legal row.forbidden row.state [7, 13, 47, 61, 103, 17791] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 103] 17791 legal_prefix0
  rw [state_prefix0]
  apply step _ _ 17791 7 139 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal6 : legal row.forbidden row.state [7, 13, 47, 61, 127, 563] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 127] 563 legal_prefix1
  rw [state_prefix1]
  apply step _ _ 563 2 141 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal7 : legal row.forbidden row.state [7, 13, 47, 61, 127, 751] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 127] 751 legal_prefix1
  rw [state_prefix1]
  apply step _ _ 751 4 47 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal8 : legal row.forbidden row.state [7, 13, 47, 61, 127, 761] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 127] 761 legal_prefix1
  rw [state_prefix1]
  apply step _ _ 761 1 381 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal9 : legal row.forbidden row.state [7, 13, 47, 61, 127, 1523] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 127] 1523 legal_prefix1
  rw [state_prefix1]
  apply step _ _ 1523 2 381 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal10 : legal row.forbidden row.state [7, 13, 47, 61, 127, 1663] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 127] 1663 legal_prefix1
  rw [state_prefix1]
  apply step _ _ 1663 7 13 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal11 : legal row.forbidden row.state [7, 13, 47, 61, 127, 1667] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 127] 1667 legal_prefix1
  rw [state_prefix1]
  apply step _ _ 1667 2 417 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal12 : legal row.forbidden row.state [7, 13, 47, 61, 127, 1951] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 127] 1951 legal_prefix1
  rw [state_prefix1]
  apply step _ _ 1951 5 61 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal13 : legal row.forbidden row.state [7, 13, 47, 61, 191, 277] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 191] 277 legal_prefix2
  rw [state_prefix2]
  apply step _ _ 277 1 139 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal14 : legal row.forbidden row.state [7, 13, 47, 61, 191, 487] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 191] 487 legal_prefix2
  rw [state_prefix2]
  apply step _ _ 487 3 61 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal15 : legal row.forbidden row.state [7, 13, 47, 61, 277, 281] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 277] 281 legal_prefix3
  rw [state_prefix3]
  apply step _ _ 281 1 141 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal16 : legal row.forbidden row.state [7, 13, 47, 61, 277, 383] = true := by
  apply legal_append_one _ _ [7, 13, 47, 61, 277] 383 legal_prefix3
  rw [state_prefix3]
  apply step _ _ 383 7 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal17 : legal row.forbidden row.state [7, 13, 47, 103, 127, 191] = true := by
  apply legal_append_one _ _ [7, 13, 47, 103, 127] 191 legal_prefix4
  rw [state_prefix4]
  apply step _ _ 191 6 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal18 : legal row.forbidden row.state [7, 13, 47, 103, 127, 277] = true := by
  apply legal_append_one _ _ [7, 13, 47, 103, 127] 277 legal_prefix4
  rw [state_prefix4]
  apply step _ _ 277 1 139 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal19 : legal row.forbidden row.state [7, 13, 47, 103, 127, 383] = true := by
  apply legal_append_one _ _ [7, 13, 47, 103, 127] 383 legal_prefix4
  rw [state_prefix4]
  apply step _ _ 383 7 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal20 : legal row.forbidden row.state [7, 13, 61, 71, 103, 277] = true := by
  apply legal_append_one _ _ [7, 13, 61, 71, 103] 277 legal_prefix5
  rw [state_prefix5]
  apply step _ _ 277 1 139 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal21 : legal row.forbidden row.state [7, 13, 61, 71, 103, 283] = true := by
  apply legal_append_one _ _ [7, 13, 61, 71, 103] 283 legal_prefix5
  rw [state_prefix5]
  apply step _ _ 283 2 71 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal22 : legal row.forbidden row.state [7, 13, 61, 103, 127, 191] = true := by
  apply legal_append_one _ _ [7, 13, 61, 103, 127] 191 legal_prefix7
  rw [state_prefix7]
  apply step _ _ 191 6 3 (by norm_num1) (by decide) (by decide) (by decide +kernel)
private theorem legal23 : legal row.forbidden row.state [7, 13, 61, 103, 127, 277] = true := by
  apply legal_append_one _ _ [7, 13, 61, 103, 127] 277 legal_prefix7
  rw [state_prefix7]
  apply step _ _ 277 1 139 (by norm_num1) (by decide) (by decide) (by decide +kernel)

private theorem frontier_legal : frontier.all (legal row.forbidden row.state) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [frontier,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact legal0
  · exact legal1
  · exact legal2
  · exact legal3
  · exact legal4
  · exact legal5
  · exact legal6
  · exact legal7
  · exact legal8
  · exact legal9
  · exact legal10
  · exact legal11
  · exact legal12
  · exact legal13
  · exact legal14
  · exact legal15
  · exact legal16
  · exact legal17
  · exact legal18
  · exact legal19
  · exact legal20
  · exact legal21
  · exact legal22
  · exact legal23

theorem row_iff_frontier : Empty row.state ↔ ∀ p ∈ frontier, Empty (after row.state p) := by
  constructor
  · intro parent p hp
    exact exclusion_at_leaf (List.all_eq_true.mp frontier_legal p hp) parent
  · exact @row_of_frontier

#print axioms frontier_prefix
#print axioms row_iff_frontier
end Core3139LeafH3.Reduced
