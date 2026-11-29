import No31Astra3BFinish
import No31Astra4367127

namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139ExponentCover Core3139AstraNo31 Core3139SmallRows Core3139SeedRows
theorem only_43_67_103 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    47∉P ∧ 43∈P ∧ 67∈P ∧ 103∈tail P .p43_67 ∧
      Model false blocked (target a) (take Pair.p43_67.state 103) ((tail P .p43_67).erase 103) ∧
      ∃ q∈(tail P .p43_67).erase 103, 139∣q+1 ∧ 11953≤q := by
  obtain ⟨n47,m43,m67,x,hx,mx,N,donor,hm,d,_,top⟩ := two_triples large reg hp E h31
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨n47,m43,m67,mx,N,donor,hm,d,top rfl⟩
  · exact (impossible_43_67_127 large hp E
      (known_block_sub (i:=.p43_67) large hp E h31 m43 m67 mx) N).elim

#print axioms only_43_67_103
end Core3139LeafNo31.Astra3B
