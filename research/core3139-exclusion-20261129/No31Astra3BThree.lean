import No31Astra3BFour
import No31Astra3BClosed3
namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139SeedRows Core3139AstraNo31 Core3139ExponentCover Core3139SmallRows

theorem impossible_271_277 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) (mq : 271∈P) (mx : 277∈P)
    (M : Model false blocked (target a) (pairState 271 277) (remPair P 271 277)) : False := by
  obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
  exact Closed3.empty lo hi M (pair_allowed (by omega) hp E sub M (fun _ => mq) (Or.inl rfl))

def three : Finset (ℕ×ℕ) := {(257,271),(257,277),(277,383)}

theorem three_extensions {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P)) :
    ∃ q x, (q,x)∈three ∧ q∈rem43103127 P ∧ x∈(rem43103127 P).erase q ∧
      Model false blocked (target a) (pairState q x) (remPair P q x) ∧
      remainingDemand43103127 q x∣∏ r∈remPair P q x,(r+1) ∧
      ∃ r∈remPair P q x, 4447≤r ∧ 139∣r+1 := by
  obtain ⟨q,x,mem,mq,mx,N,d,donor⟩ := four_extensions large reg hp E sub M
  refine ⟨q,x,?_,mq,mx,N,d,donor⟩
  simp only [four,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | decide |
    exact (impossible_271_277 large hp E sub (member43103127 mq)
      (member43103127 (Finset.mem_of_mem_erase mx)) N).elim

#print axioms three_extensions
#print axioms impossible_271_277
end Core3139LeafNo31.Astra3B
