import No31Astra43103127
namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139Candidates Core3139Search

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

abbrev rem43103127 (P : Finset ℕ) := (tail P .p43_103).erase 127
def seed17state43103127 := reservedState 127 17 32603202129 40

theorem member43103127 {P : Finset ℕ} {q : ℕ} (h : q∈rem43103127 P) : q∈P := by
  simp only [rem43103127,tail,Core3139AstraNo31.residual,Finset.mem_erase] at h
  exact h.2.2.2.2.2.2.2

theorem reserve17_43103127 {a : ℕ} {P : Finset ℕ} (large : 81≤a)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (sd : 17∣2^a+1) (M : Model false blocked (target a) state43103127 (rem43103127 P)) :
    Model false blocked (target a) seed17state43103127 (rem43103127 P) :=
  cancel_known (z:=27027) (by omega) E sub sd M (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The floor of a child model identifies the least prime even when a different
seed reservation changes the stock of its parent. -/
theorem retake_43103127 {T : ℚ} {R : Finset ℕ} {s t : State} {q : ℕ}
    (N : Model false blocked T t R) (hq : q∈R)
    (child : Model false blocked T (take s q) (R.erase q)) :
    Model false blocked T (take t q) (R.erase q) := by
  apply (present_child N hq ?_).2.2.2
  intro r hr
  by_cases e : r=q
  · omega
  · exact Nat.le_of_lt (child.members r (Finset.mem_erase.mpr ⟨e,hr⟩)).2.2.2.2.2

private def st191 : Stock := [(43,1),(103,1),(127,1),(139,2),(191,1)]
private theorem reject191 : check false blocked (numerator 30) (2^30)
    (fun _ _ => false) (fun _ _ _ => false) 12 st191 (take seed17state43103127 191) = true := by
  decide +kernel

/-- The fourth prime 191 forces a reservation of 17, after which the interval closes. -/
theorem impossible_43_103_127_191 {a : ℕ} {P : Finset ℕ} (large : 81≤a)
    (hp : admissible P) (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) state43103127 (rem43103127 P))
    (h191 : 191∈rem43103127 P)
    (C : Model false blocked (target a) (take state43103127 191) ((rem43103127 P).erase 191)) : False := by
  have sd := (saturated_height_of_shift (by omega) hp E (sub (by decide)) (sub (by decide))
    (member43103127 h191) (by decide) (by decide)).2
  have reserved := reserve17_43103127 large E sub sd M
  have next := retake_43103127 reserved h191 C
  obtain ⟨lo,hi⟩ := target_in_interval (p:=30) (a:=a) (by omega)
  exact exclude_checked lo hi (by decide +kernel : stockValue st191=(take seed17state43103127 191).stock)
    (by decide +kernel) next reject191

#print axioms impossible_43_103_127_191
end Core3139LeafNo31
