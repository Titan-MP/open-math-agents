import No31Astra3AFinal
import No31Astra4367127

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139ExponentCover Core3139AstraNo31
set_option maxRecDepth 32768

/-- Excluding both children of the pair 43, 67 leaves a single ordered triple. -/
theorem only_43_103_127 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    47∉P ∧ 67∉P ∧ 43∈P ∧ 103∈P ∧ 127∈tail P .p43_103 ∧
      Model false blocked (target a) (take Pair.p43_103.state 127) ((tail P .p43_103).erase 127) ∧
      ∃ q∈(tail P .p43_103).erase 127, 139∣q+1 ∧ 1667≤q ∧ q≠3613 := by
  obtain ⟨absent,i,x,good,p1,p2,xt,M,donor⟩ := three_triples large reg hp E h31
  rcases good with ⟨rfl,hx⟩ | ⟨rfl,rfl⟩
  · have sub := known_block_sub large hp E h31 p1 p2 xt
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (Third103.impossible_43_67_103 large hp E sub M).elim
    · exact (impossible_43_67_127 large hp E sub M).elim
  · obtain ⟨q,hq,div,lb,_,ne,_⟩ := donor
    have n67 : 67∉P := by
      intro mem
      have hr : 67∈(tail P .p43_103).erase 127 := by
        simp [tail,Core3139AstraNo31.residual,Pair.first,Pair.second,mem]
      have prev := (M.members 67 hr).2.2.2.2.2
      change 127<67 at prev
      omega
    exact ⟨absent,n67,p1,p2,xt,M,q,hq,div,lb,ne p2⟩

#print axioms only_43_103_127
end Core3139LeafNo31
