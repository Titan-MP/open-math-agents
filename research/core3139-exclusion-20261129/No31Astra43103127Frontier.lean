import No31Astra43103127Demand
import No31Astra43103127Next257
import No31Astra43103127Next271
import No31Astra43103127Next277

namespace Core3139LeafNo31
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31

def pairs43103127 : Finset (ℕ×ℕ) := {(257,271),(257,277),(271,277),(271,541),(277,383)}
def remainingDemand43103127 (q x : ℕ) := if q=277 ∨ x=277 then 1818259 else 252738001

private theorem no1667 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) (extra : 257∈P ∨ 271∈P ∨ 383∈P) :
    1667∉P := by
  intro mem
  have h11 := sub (by decide : 11∈knownBlock .p43_103 127)
  have h17 := sub (by decide : 17∈knownBlock .p43_103 127)
  rcases extra with h|h|h
  · have sb : ({11,17,257,1667}:Finset ℕ) ⊆ P := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h11 ⟨h17,h,mem⟩
    exact Core3139Ternary.ternary_budget hp E sb ((by decide +kernel :
      243∣∏ q∈({11,17,257,1667}:Finset ℕ),(q+1)).mul_left _)
  · have sd := (saturated_height_of_shift (by omega) hp E h11 h17 mem (by decide) (by decide)).2
    have ds := (by decide : 17∣271+1).trans (Finset.dvd_prod_of_mem (fun q:ℕ => q+1) h)
    exact Core3139LowSeedSquares.no_square (fun q h => (hp q h).1) E
      (by decide : Nat.Prime 17) (by decide) (by decide) (mul_dvd_mul (sd.mul_right _) ds)
  · have sb : ({11,17,383,1667}:Finset ℕ) ⊆ P := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h11 ⟨h17,h,mem⟩
    exact Core3139Ternary.ternary_budget hp E sb ((by decide +kernel :
      243∣∏ q∈({11,17,383,1667}:Finset ℕ),(q+1)).mul_left _)

private theorem large_donor {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (extra : 257∈P ∨ 271∈P ∨ 383∈P) :
    ∃ r∈P, 4447≤r ∧ 139∣r+1 := by
  obtain ⟨r,hr,dr,lb,_,n3613,_⟩ := compulsory_donor (by omega) reg hp E (sub (by decide)) (sub (by decide))
  refine ⟨r,hr,?_,dr⟩
  have ne := n3613 (sub (by decide))
  have n1667 : r≠1667 := fun e => no1667 large hp E sub extra (e ▸ hr)
  by_contra! small
  obtain ⟨k,hk⟩ := dr
  have row : ∀ k : Fin 32, 1667≤139*k.val-1 → (139*k.val-1).Prime →
      139*k.val-1=1667 ∨ 139*k.val-1=3613 := by decide +kernel
  have e : 139*k-1=r := by omega
  have t := row ⟨k,by omega⟩ (e ▸ lb) (e ▸ (hp r hr).1)
  change 139*k-1=1667 ∨ 139*k-1=3613 at t
  omega

private theorem paths {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P)) :
    ∃ q x, (q,x)∈pairs43103127 ∧ q∈rem43103127 P ∧ x∈(rem43103127 P).erase q ∧
      Model false blocked (target a) (take (take state43103127 q) x) (((rem43103127 P).erase q).erase x) := by
  obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
  obtain ⟨q,hq,mq,C⟩ := four_after_43_103_127 lo hi M
  simp only [fourth43103127,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact (impossible_43_103_127_191 large hp E sub M mq C).elim
  · obtain ⟨x,hx,mx,N⟩ := next_43_103_127_257 lo hi C
    simp only [fifth43103127_257,Finset.mem_insert,Finset.mem_singleton] at hx
    exact ⟨257,x,by rcases hx with rfl|rfl <;> decide,mq,mx,N⟩
  · obtain ⟨x,hx,mx,N⟩ := next_43_103_127_271 lo hi C
    have no := absent383_of_271 (by omega) hp E (sub (by decide)) (sub (by decide)) (member43103127 mq)
    have ne : x≠383 := fun e => no (e ▸ member43103127 (Finset.mem_of_mem_erase mx))
    simp only [fifth43103127_271,Finset.mem_insert,Finset.mem_singleton] at hx
    exact ⟨271,x,by rcases hx with rfl|rfl|rfl <;> first | decide | contradiction,mq,mx,N⟩
  · obtain ⟨x,hx,mx,N⟩ := next_43_103_127_277 lo hi C
    obtain rfl : x=383 := Finset.mem_singleton.mp hx
    exact ⟨277,383,by decide,mq,mx,N⟩

/-- Only five ordered extensions survive. Their residual successors pay for
103 and 127 and respectively one or two copies of 139. One 139-donor is
at least 4447 in every case. -/
theorem five_extensions_43_103_127 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P)) :
    ∃ q x, (q,x)∈pairs43103127 ∧ q∈rem43103127 P ∧ x∈(rem43103127 P).erase q ∧
      let R := ((rem43103127 P).erase q).erase x
      Model false blocked (target a) (take (take state43103127 q) x) R ∧
      remainingDemand43103127 q x∣∏ r∈R,(r+1) ∧ ∃ r∈R, 4447≤r ∧ 139∣r+1 := by
  obtain ⟨q,x,h,mq,mx,N⟩ := paths large hp E sub M
  refine ⟨q,x,h,mq,mx,N,?_,?_⟩
  · have d := joint_demand_43_103_127 reg E sub
    simp only [pairs43103127,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact joint_demand_after_two (g:=1) (h:=70176) d mq mx (by decide) (by decide) (by decide) (by decide)
    · exact joint_demand_after_two (g:=139) (h:=516) d mq mx (by decide) (by decide) (by decide) (by decide)
    · exact joint_demand_after_two (g:=139) (h:=544) d mq mx (by decide) (by decide) (by decide) (by decide)
    · exact joint_demand_after_two (g:=1) (h:=147424) d mq mx (by decide) (by decide) (by decide) (by decide)
    · exact joint_demand_after_two (g:=139) (h:=768) d mq mx (by decide) (by decide) (by decide) (by decide)
  · have m1 := member43103127 mq
    have m2 := member43103127 (Finset.mem_of_mem_erase mx)
    simp only [pairs43103127,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    have extra : 257∈P ∨ 271∈P ∨ 383∈P := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    obtain ⟨r,mr,lb,dr⟩ := large_donor large reg hp E sub extra
    refine ⟨r,?_,lb,dr⟩
    have b : q≤541 ∧ x≤541 := by omega
    simp only [rem43103127,tail,Core3139AstraNo31.residual,Pair.first,Pair.second,Finset.mem_erase]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,mr⟩

#print axioms five_extensions_43_103_127
end Core3139LeafNo31
