import No31Astra3BTwo
import No31Astra3BHeight
import No31Astra3BClosed2
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139SeedRows Core3139AstraNo31 Core3139ExponentCover Core3139SmallRows

theorem impossible_257_277 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) (mq : 257∈P) (mx : 277∈P)
    (M : Model false blocked (target a) (pairState 257 277) (remPair P 257 277)) : False := by
  obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
  obtain hs|hs := (even_and_seed (by omega) hp E (sub (by decide)) (sub (by decide)) mq
    (by decide) (by decide) (by decide)).2
  · exact Height.left large hp E hs M
  · exact Closed2.empty lo hi M (pair_allowed (by omega) hp E sub M (fun z => by contradiction)
      (Or.inr ⟨by decide,by decide,by decide,hs⟩))

def one : Finset (ℕ×ℕ) := {(277,383)}

theorem one_extensions {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P)) :
    ∃ q x, (q,x)∈one ∧ q∈rem43103127 P ∧ x∈(rem43103127 P).erase q ∧
      Model false blocked (target a) (pairState q x) (remPair P q x) ∧
      remainingDemand43103127 q x∣∏ r∈remPair P q x,(r+1) ∧
      ∃ r∈remPair P q x, 4447≤r ∧ 139∣r+1 := by
  obtain ⟨q,x,mem,mq,mx,N,d,donor⟩ := two_extensions large reg hp E sub M
  refine ⟨q,x,?_,mq,mx,N,d,donor⟩
  simp only [two,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | decide |
    exact (impossible_257_277 large hp E sub (member43103127 mq)
      (member43103127 (Finset.mem_of_mem_erase mx)) N).elim

#print axioms one_extensions
#print axioms impossible_257_277
end Core3139LeafNo31.Astra3B
