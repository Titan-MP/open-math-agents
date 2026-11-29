import No31NextFrontier
import No31NextInterval103257

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139ExponentCover Core3139AstraNo31

/-- The no-31 alternative for a registered, large exponent reduces to
three ordered support triples, each carrying its original model and donor. -/
theorem three_triples {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    47∉P ∧ ∃ (i : Pair) (x : ℕ),
      ((i=.p43_67 ∧ x∈({103,127}:Finset ℕ)) ∨ (i=.p43_103 ∧ x=127)) ∧
      i.first∈P ∧ i.second∈P ∧ x∈tail P i ∧
      Model false blocked (target a) (take i.state x) ((tail P i).erase x) ∧
      ∃ q∈(tail P i).erase x, 139∣q+1 ∧ 1667≤q ∧
        (67∈P → 3613≤q) ∧ (103∈P → q≠3613) ∧ (67∈P → 103∈P → 4447≤q) ∧
        (i=.p43_67 → x=103 → 11953≤q) := by
  obtain ⟨absent,i,x,good,p1,p2,xt,M,donor⟩ := four_triples large reg hp E h31
  refine ⟨absent,i,x,?_,p1,p2,xt,M,donor⟩
  rcases good with h | ⟨rfl,hx⟩
  · exact .inl h
  right
  refine ⟨rfl,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|rfl
  · exact h
  · obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
    exact (excludes_43_103_257 lo hi M).elim

#print axioms three_triples
end Core3139LeafNo31
