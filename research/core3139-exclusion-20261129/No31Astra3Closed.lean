import No31Astra3AAfter
import No31Astra3BFinish

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139ExponentCover Core3139AstraNo31

/-- No registered large balance whose residual support omits 31 exists. -/
theorem impossible_no31 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) : False := by
  obtain ⟨_,_,m43,m103,m127,M,_⟩ := only_43_103_127 large reg hp E h31
  apply Astra3B.impossible_43_103_127 large reg hp E
  · exact known_block_sub large hp E h31 m43 m103 m127
  · simpa only [state43103127,rem43103127] using M

#print axioms impossible_no31
end Core3139LeafNo31
