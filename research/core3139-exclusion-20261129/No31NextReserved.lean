import No31NextSupports
import AstraSuffixPacking

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139Candidates Core3139AstraCongruence

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def knownBlock (i : Pair) (x : ℕ) : Finset ℕ := {x,i.second,i.first,17,13,11,7}

theorem known_block_sub {a x : ℕ} {P : Finset ℕ} {i : Pair} (large : 81≤a)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) (hf : i.first∈P)
    (hs : i.second∈P) (hx : x∈tail P i) : knownBlock i x ⊆ P := by
  have h7 := Core3139Mandatory.seven_mem (by omega) hp E
  have h11 := Core3139Mandatory.eleven_mem (by omega) hp E
  have forced := (Core3139SupportChoices.forced_choices (by omega) hp E).1
  have both : 13∈P ∧ 17∈P := by tauto
  have mx : x∈P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))))
  simpa only [knownBlock,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
    And.intro mx ⟨hs,hf,both.2,both.1,h11,h7⟩

def reservedState (previous seed stock bits : ℕ) : State :=
  { initial seed stock bits with previous := previous }

/-- Cancel a known seed and the seven support primes, retaining the floor
of the already conditioned third-prime model. -/
theorem cancel_known {a x seed stock bits z : ℕ} {P : Finset ℕ} {i : Pair}
    (ha : 0<a) (E : Balance a P) (sub : knownBlock i x ⊆ P) (sd : seed∣2^a+1)
    (M : Model false blocked (target a) (take i.state x) ((tail P i).erase x))
    (hs : 0<seed) (hv : 0<stock) (odd : ¬2∣seed*stock) (hz : 0<z)
    (ds : stock∣(take i.state x).stock)
    (top : 2^21*(∏ q∈knownBlock i x,(q+1))=z*2^bits)
    (bot : D*(∏ q∈knownBlock i x,q)=z*(seed*stock)) :
    Model false blocked (target a) (reservedState x seed stock bits) ((tail P i).erase x) := by
  have eq : P\knownBlock i x = (tail P i).erase x := by
    simp only [knownBlock,tail,Core3139AstraNo31.residual,Finset.sdiff_insert,
      Finset.sdiff_singleton_eq_erase]
  have balance := E
  unfold Balance at balance
  rw [←Finset.prod_sdiff sub (f:=fun q => q+1),←Finset.prod_sdiff sub (f:=fun q => q),eq] at balance
  have N : Model false blocked (target a) (initial seed stock bits) ((tail P i).erase x) := by
    apply of_cancelled_balance ha hs hv odd sd
    · intro q h
      obtain ⟨pr,ne2,ne3,nd,nf,_⟩ := M.members q h
      exact ⟨pr,ne2,ne3,fun d => nd (d.trans ds),nf⟩
    · apply Nat.eq_of_mul_eq_mul_left hz
      calc
        _ = (2^a+1)*(z*2^bits)*(∏ q∈(tail P i).erase x,(q+1)) := by ring
        _ = (2^a+1)*2^21*((∏ q∈(tail P i).erase x,(q+1))*(∏ q∈knownBlock i x,(q+1))) := by rw [←top]; ring
        _ = 2^(a+1)*D*((∏ q∈(tail P i).erase x,q)*(∏ q∈knownBlock i x,q)) := balance
        _ = 2^(a+1)*(D*(∏ q∈knownBlock i x,q))*(∏ q∈(tail P i).erase x,q) := by ring
        _ = _ := by rw [bot]; ring
  refine {N with members := ?_}
  intro q h
  obtain ⟨pr,n2,n3,nd,nf,_⟩ := N.members q h
  exact ⟨pr,n2,n3,nd,nf,(M.members q h).2.2.2.2.2⟩

private def s191 := reservedState 191 17 16344387419 39
private def st191 : Stock := [(43,1),(103,1),(139,2),(191,1)]
private theorem reject191 : Core3139Packing.reject blocked (numerator 18) (2^18) 1 4 0 st191 s191 = true := by decide +kernel

theorem impossible_43_103_191 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 191 ⊆ P)
    (M : Model false blocked (target a) (take Pair.p43_103.state 191) ((tail P .p43_103).erase 191)) : False := by
  have sd := (saturated_height_of_shift (by omega) hp E (sub (by decide)) (sub (by decide))
    (x:=191) (sub (by decide)) (by decide) (by decide)).2
  have N : Model false blocked (target a) s191 ((tail P .p43_103).erase 191) :=
    cancel_known (z:=81081) (by omega) E sub sd M (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have no := Core3139Packing.reject_sound (by decide : 0<numerator 18) (by decide : 0<2^18)
    (target_in_interval (p:=18) (a:=a) (by omega)).1 1 4 0 st191 s191 _
    (by decide +kernel) (by decide +kernel) N
  exact Bool.noConfusion (no.symm.trans reject191)

#print axioms cancel_known
#print axioms impossible_43_103_191
end Core3139LeafNo31
