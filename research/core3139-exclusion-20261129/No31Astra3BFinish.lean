import No31Astra3BLast
import H2Astra3Q1531
namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139ExponentCover Core3139AstraNo31 Core3139SmallRows Core3139SeedRows
open Core3139HeightTwoLeaves

/-- The original balance cannot realize the ordered no-31 triple 43, 103, 127. -/
theorem impossible_43_103_127 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P)) : False := by
  obtain ⟨_,_,_,N⟩ := last_1531 large reg hp E sub M
  obtain ⟨lo,hi⟩ := target_in_interval (p:=70) (a:=a) (by omega)
  exact Astra3Q1531.closed lo hi N

#print axioms impossible_43_103_127
end Core3139LeafNo31.Astra3B

namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139ExponentCover Core3139AstraNo31 Core3139SmallRows Core3139SeedRows

/-- In the registered branch omitting 31, every admissible balance now has
ordered pair (43,67) and third prime 103 or 127. -/
theorem two_triples {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    47∉P ∧ 43∈P ∧ 67∈P ∧ ∃ x∈({103,127}:Finset ℕ), x∈tail P .p43_67 ∧
      Model false blocked (target a) (take Pair.p43_67.state x) ((tail P .p43_67).erase x) ∧
      ∃ q∈(tail P .p43_67).erase x, 139∣q+1 ∧ 3613≤q ∧ (x=103 → 11953≤q) := by
  obtain ⟨n47,i,x,alt,m1,m2,mx,N,q,hq,d,lb,lb67,n103,both,top⟩ := three_triples large reg hp E h31
  rcases alt with ⟨rfl,hx⟩ | ⟨rfl,rfl⟩
  · exact ⟨n47,m1,m2,x,hx,mx,N,q,hq,d,lb67 m2,top rfl⟩
  · exact (impossible_43_103_127 large reg hp E (known_block_sub large hp E h31 m1 m2 mx) N).elim

#print axioms two_triples
end Core3139LeafNo31.Astra3B
