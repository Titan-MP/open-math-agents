import No31NextReserved
namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139Candidates
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The successor of 271 uses 17. The simultaneous presence of 383
would make the ternary budget force that same prime into the seed. -/
theorem absent383_of_271 {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h271 : 271∈P) : 383∉P := by
  intro h
  have sd := (saturated_height_of_shift ha hp E h11 h17 h (by decide) (by decide)).2
  have hd := (by decide : 17∣271+1).trans (Finset.dvd_prod_of_mem (fun p:ℕ => p+1) h271)
  exact Core3139LowSeedSquares.no_square (fun q h => (hp q h).1) E
    (by decide : Nat.Prime 17) (by decide) (by decide) (mul_dvd_mul (sd.mul_right _) hd)

private def s271 := take Pair.p43_103.state 271
private def st271 : Stock := [(3,1),(43,1),(103,1),(139,2),(271,1)]
private theorem reject271 : Core3139Packing.reject (insert 383 blocked) (numerator 18) (2^18)
    1 16 6 st271 s271 = true := by decide +kernel

theorem impossible_43_103_271 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 271 ⊆ P)
    (M : Model false blocked (target a) (take Pair.p43_103.state 271) ((tail P .p43_103).erase 271)) : False := by
  have no383 := absent383_of_271 (by omega) hp E (sub (by decide)) (sub (by decide)) (sub (by decide))
  have N : Model false (insert 383 blocked) (target a) s271 ((tail P .p43_103).erase 271) := by
    refine {M with members := ?_}
    intro q h
    obtain ⟨pr,n2,n3,nd,nf,prev⟩ := M.members q h
    have inP : q∈P := by
      simp only [tail,Core3139AstraNo31.residual,Finset.mem_erase] at h
      exact h.2.2.2.2.2.2.2
    have n383 : q≠383 := fun e => no383 (e ▸ inP)
    exact ⟨pr,n2,n3,nd,by simp [n383,nf],prev⟩
  have no := Core3139Packing.reject_sound (by decide : 0<numerator 18) (by decide : 0<2^18)
    (target_in_interval (p:=18) (a:=a) (by omega)).1 1 16 6 st271 s271 _
    (by decide +kernel) (by decide +kernel) N
  exact Bool.noConfusion (no.symm.trans reject271)

#print axioms absent383_of_271
#print axioms impossible_43_103_271
end Core3139LeafNo31
