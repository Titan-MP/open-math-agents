import Astra4StrategyCombined

namespace Core3139Astra4Strategy

theorem prefix_counts : (highPrefixes true).length = 4 ∧ (highPrefixes true).Nodup ∧
    (highPrefixes false).length = 5 ∧ (highPrefixes false).Nodup := by decide +kernel

theorem intermediate_exact : intermediateHeights = [20, 24, 33, 34, 35, 41, 44, 45, 46, 47, 49, 50, 51, 53, 54, 56, 57, 59, 60, 67, 68, 69, 70, 74, 76, 78, 79, 80, 82, 84, 85, 87, 89, 92, 95, 97, 98, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 119, 120, 121, 123, 124, 126, 127, 128, 129, 130, 131, 134, 135, 136, 137, 138, 139] := by decide +kernel

open Core3139Rows Core3139SeedRows Core3139SmallRows Core3139ExponentCover

/-- Each old pair of unrestricted high interval exclusions implies empty
arithmetic exponent sets at all 68 remaining heights. -/
theorem empty_middle_of_high_rows
    (without61 : excludes true (insert 31 (insert 61 spent)) 170 with31)
    (with61 : excludes true (insert 61 (insert 31 spent)) 170 with31and61)
    {t : ℕ} (index : t ∈ intermediateHeights) : exponentsAt t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨large,reg,k,hk,ha,P,hp,E⟩
  have ht : 8 ≤ t := (of_decide_eq_true (List.mem_filter.mp index).2).1
  have h31 : 31∈P := by
    by_contra absent
    exact Core3139LeafNo31.impossible_no31 (by omega) reg hp E absent
  have hpr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 ∧ p∉spent := by
    intro p hm
    obtain ⟨pr,h2,hF⟩ := hp p hm
    exact ⟨pr,h2,fun e => hF (e ▸ (by decide : 3∈spent)),
                 fun e => hF (e ▸ (by decide : 139∈spent)),hF⟩
  obtain ⟨lo,hi⟩ := target_in_interval (p:=170) (a:=a) (by omega)
  rcases rows_high (by omega : 0<a) ht hk ha hpr h31 E with ⟨_,M⟩ | ⟨_,M⟩
  · exact without61 lo hi M
  · exact with61 lo hi M

#check terminal_size
#check deletion_150
#check high_odd_model
#check high_prefix
#check finite_R8_of_fixed_heights
#check intermediate_or_high
#check finite_R8_of_68_heights
#print axioms FermatShift.exclude_heights
#print axioms terminal_size
#print axioms deletion_150
#print axioms high_odd_model
#print axioms high_prefix
#print axioms finite_R8_of_fixed_heights
#print axioms intermediate_length
#print axioms intermediate_or_high
#print axioms intermediate_exact
#print axioms empty_middle_of_high_rows
#print axioms prefix_counts
#print axioms finite_R8_of_68_heights
end Core3139Astra4Strategy
