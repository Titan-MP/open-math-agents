import No31NextThree
import No31Astra4367127

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139ExponentCover Core3139AstraNo31

/-- After excluding the `(43,67,127)` child, every registered no-31
model lies in one of the two indicated ordered support triples. -/
theorem two_triples {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    47∉P ∧ ∃ (i : Pair) (x : ℕ),
      ((i=.p43_67 ∧ x=103) ∨ (i=.p43_103 ∧ x=127)) ∧
      i.first∈P ∧ i.second∈P ∧ x∈tail P i ∧
      Model false blocked (target a) (take i.state x) ((tail P i).erase x) ∧
      ∃ q∈(tail P i).erase x, 139∣q+1 ∧ 1667≤q ∧
        (67∈P → 3613≤q) ∧ (103∈P → q≠3613) ∧ (67∈P → 103∈P → 4447≤q) ∧
        (i=.p43_67 → x=103 → 11953≤q) := by
  obtain ⟨absent,i,x,good,p1,p2,xt,M,donor⟩ := three_triples large reg hp E h31
  refine ⟨absent,i,x,?_,p1,p2,xt,M,donor⟩
  rcases good with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · left
    refine ⟨rfl,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact h
    · subst x
      have sub := known_block_sub large hp E h31 p1 p2 xt
      exact (impossible_43_67_127 large hp E sub M).elim
  · exact .inr ⟨rfl,hx⟩

#print axioms two_triples
end Core3139LeafNo31
