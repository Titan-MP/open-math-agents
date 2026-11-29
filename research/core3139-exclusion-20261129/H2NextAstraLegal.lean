import H2NextAstraJoin

/-! Legal rewind for the four ninth-prime paths. The explicit shift proof is
the arithmetic method from the earlier height-three frontier. -/
namespace Core3139HeightTwoLeaves.NextFour
open Core3139Prefix Core3139LowFrontier Core3139LowSeed
open NextDeep
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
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

private theorem state277 : after base [127,257,277] = (⟨277,129440039951,4398046511104,2200480679167,false⟩ : State) := by
    rw [state_at_stem]
    simp only [after]
    rw [take_by_shift _ 127 7 1 (by decide) (by decide), take_by_shift _ 257 1 129 (by decide) (by decide), take_by_shift _ 277 1 139 (by decide) (by decide)]
    rfl

private theorem legal277 : legal F base [127, 257, 277] = true := by
  rw [state_at_stem]
  decide +kernel

private theorem legal4111 : legal F base [127, 257, 277, 4111] = true := by
  apply legal_append_one _ _ [127, 257, 277] 4111 legal277
  rw [state277]
  apply step _ _ 4111 4 257 (by norm_num1) (by decide) (by decide) (by decide +kernel)

private theorem legal4447 : legal F base [127, 257, 277, 4447] = true := by
  apply legal_append_one _ _ [127, 257, 277] 4447 legal277
  rw [state277]
  apply step _ _ 4447 5 139 (by norm_num1) (by decide) (by decide) (by decide +kernel)

private theorem state383 : after base [127,277,383] = (⟨383,8294739369467,281474976710656,141010569280939,false⟩ : State) := by
    rw [state_at_stem]
    simp only [after]
    rw [take_by_shift _ 127 7 1 (by decide) (by decide), take_by_shift _ 277 1 139 (by decide) (by decide), take_by_shift _ 383 7 3 (by decide) (by decide)]
    rfl

private theorem legal383 : legal F base [127, 277, 383] = true := by
  rw [state_at_stem]
  decide +kernel

private theorem legal823 : legal F base [127, 277, 383, 823] = true := by
  apply legal_append_one _ _ [127, 277, 383] 823 legal383
  rw [state383]
  apply step _ _ 823 3 103 (by norm_num1) (by decide) (by decide) (by decide +kernel)

private theorem legal1531 : legal F base [127, 277, 383, 1531] = true := by
  apply legal_append_one _ _ [127, 277, 383] 1531 legal383
  rw [state383]
  apply step _ _ 1531 2 383 (by norm_num1) (by decide) (by decide) (by decide +kernel)

theorem suffixes_legal : ∀ p∈suffixes4, legal F base p = true := by
  intro p hp
  simp only [suffixes4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact legal4111
  · exact legal4447
  · exact legal823
  · exact legal1531

#print axioms suffixes_legal
end Core3139HeightTwoLeaves.NextFour
