import No31NextReserve257
import No31NextExclude271
import No31NextExclude277
import No31NextDonor103

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31

/-- Four exact support prefixes remain after the height-two exclusion,
the ternary budget and the four packed leaf exclusions. -/
theorem four_triples {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    47∉P ∧ ∃ (i : Pair) (x : ℕ),
      ((i=.p43_67 ∧ x∈({103,127}:Finset ℕ)) ∨
       (i=.p43_103 ∧ x∈({127,257}:Finset ℕ))) ∧
      i.first∈P ∧ i.second∈P ∧ x∈tail P i ∧
      Model false blocked (target a) (take i.state x) ((tail P i).erase x) ∧
      ∃ q∈(tail P i).erase x, 139∣q+1 ∧ 1667≤q ∧
        (67∈P → 3613≤q) ∧ (103∈P → q≠3613) ∧ (67∈P → 103∈P → 4447≤q) ∧
        (i=.p43_67 → x=103 → 11953≤q) := by
  obtain ⟨absent,i,x,good,p1,p2,hx,xt,M,q,hq,hd,lb,h67,h103,hboth⟩ :=
    triple_support large reg hp E h31
  have sub := known_block_sub large hp E h31 p1 p2 xt
  have choices : (i=.p43_67 ∧ x∈({103,127}:Finset ℕ)) ∨
       (i=.p43_103 ∧ x∈({127,257}:Finset ℕ)) := by
    rcases good with rfl|rfl
    · left
      refine ⟨rfl,?_⟩
      have n257 : x≠257 := by
        intro h; subst x
        exact impossible_43_67_257 large hp E sub M
      have n277 : x≠277 := by
        intro h; subst x
        obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
        exact excludes_43_67_277 lo hi M
      simpa [triples,n257,n277] using hx
    · right
      refine ⟨rfl,?_⟩
      have n191 : x≠191 := by
        intro h; subst x
        exact impossible_43_103_191 large hp E sub M
      have n271 : x≠271 := by
        intro h; subst x
        exact impossible_43_103_271 large hp E sub M
      simpa [triples,n191,n271] using hx
  refine ⟨absent,i,x,choices,p1,p2,xt,M,?_⟩
  by_cases spec : i=.p43_67 ∧ x=103
  · obtain ⟨rfl,rfl⟩ := spec
    obtain ⟨r,hr,high,div⟩ := large_donor_43_67_103 (by omega) reg hp E
      (sub (by decide)) (sub (by decide)) p2 M
    exact ⟨r,hr,div,by omega,by intros; omega,by intros; omega,by intros; omega,by intros; omega⟩
  · exact ⟨q,hq,hd,lb,h67,h103,hboth,fun hi he => (spec ⟨hi,he⟩).elim⟩

#print axioms four_triples
end Core3139LeafNo31
