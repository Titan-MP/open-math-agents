import No31Astra3BOne
namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139ExponentCover Core3139AstraNo31 Core3139SmallRows
open Core3139SeedRows Core3139LowFrontier Core3139HeightTwoLeaves Core3139HeightTwoLeaves.NextDeep

/-- The only possible sixth successor is 1531 and its remaining support realizes
the designated height-two row. -/
theorem last_1531 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P)) :
    277∈rem43103127 P ∧ 383∈(rem43103127 P).erase 277 ∧
    Prefix (remPair P 277 383) [1531] ∧
    Model false F (target a) (after base [127,277,383,1531]) ((remPair P 277 383).erase 1531) := by
  obtain ⟨q,x,mem,mq,mx,N,_,_⟩ := one_extensions large reg hp E sub M
  obtain ⟨rfl,rfl⟩ : q=277 ∧ x=383 := by simpa only [one,Finset.mem_singleton,Prod.mk.injEq] using mem
  exact ⟨mq,mx,Height.right large hp E sub (member43103127 (Finset.mem_of_mem_erase mx)) N⟩

#print axioms last_1531
end Core3139LeafNo31.Astra3B
