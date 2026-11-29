import No31Astra3BRule
import No31Astra3BClosed4
namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139SeedRows Core3139AstraNo31 Core3139ExponentCover Core3139SmallRows

theorem impossible_271_541 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) (h271 : 271∈P)
    (M : Model false blocked (target a) (pairState 271 541) (remPair P 271 541)) : False := by
  obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
  exact Closed4.empty lo hi M (pair_allowed (by omega) hp E sub M (fun _ => h271) (Or.inl rfl))

def four : Finset (ℕ×ℕ) := {(257,271),(257,277),(271,277),(277,383)}

theorem four_extensions {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P)) :
    ∃ q x, (q,x)∈four ∧ q∈rem43103127 P ∧ x∈(rem43103127 P).erase q ∧
      Model false blocked (target a) (pairState q x) (remPair P q x) ∧
      remainingDemand43103127 q x∣∏ r∈remPair P q x,(r+1) ∧
      ∃ r∈remPair P q x, 4447≤r ∧ 139∣r+1 := by
  obtain ⟨q,x,mem,mq,mx,N,d,donor⟩ := five_extensions_43_103_127 large reg hp E sub M
  refine ⟨q,x,?_,mq,mx,N,d,donor⟩
  simp only [pairs43103127,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | decide |
    exact (impossible_271_541 large hp E sub (member43103127 mq) N).elim

#print axioms impossible_271_541
#print axioms four_extensions
end Core3139LeafNo31.Astra3B
