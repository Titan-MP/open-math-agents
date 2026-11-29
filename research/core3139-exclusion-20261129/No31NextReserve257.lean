import No31NextReserved
namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139Candidates Core3139AstraCongruence

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The successors of 11, 17 and 257 exhaust the ternary budget. The
seed has an odd prime congruent to 2 modulo 3; the successor of 67 has
already consumed 17, leaving only 257. -/
theorem seed_257_of_67 {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h67 : 67∈P) (h257 : 257∈P) :
    257∣2^a+1 := by
  let B : Finset ℕ := {11,17,257}
  have sub : B⊆P := by
    simp only [B,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨h11,h17,h257⟩
  have full : 81∣∏ p∈B,(p+1) := by decide +kernel
  have even : a%2=0 := by
    by_contra h
    have odd : Odd a := ⟨a/2,by omega⟩
    have div : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    exact Core3139Ternary.ternary_budget hp E sub (mul_dvd_mul div full)
  have residue : ((2:ℕ)^a+1)%3=2 := by
    rw [show a=2*(a/2) by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨p,pr,hd,hm⟩ := prime_two_mod_three residue
  have p2 : p≠2 := by intro e; subst p; have := dvd_pow_self 2 ha.ne'; omega
  have mem := seed_member hp E pr p2 (outside_core pr hm) hd
  have small : p∈B := by
    by_contra n
    apply Core3139Ternary.ternary_budget hp E (Finset.insert_subset mem sub)
    rw [Finset.prod_insert n]
    exact (mul_dvd_mul (show 3∣p+1 by omega) full).mul_left _
  have sq : p∣(2^(a/2))^(2^1)+1 := by simpa only [pow_one,←pow_mul,show a/2*2=a by omega] using hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt pr p2 sq
  norm_num at hk
  have n17 : p≠17 := by
    intro e
    have d17 : 17∣2^a+1 := e ▸ hd
    have d := (by decide : 17∣67+1).trans (Finset.dvd_prod_of_mem (fun q:ℕ => q+1) h67)
    exact Core3139LowSeedSquares.no_square (fun q h => (hp q h).1) E (by decide : Nat.Prime 17)
      (by decide) (by decide) (mul_dvd_mul (d17.mul_right _) d)
  have e : p=257 := by simp only [B,Finset.mem_insert,Finset.mem_singleton] at small; omega
  exact e ▸ hd

private def s257 := reservedState 257 257 16828591 33
private def st257 : Stock := [(13,1),(67,1),(139,2)]
private theorem reject257 : Core3139Packing.reject blocked (numerator 18) (2^18) 2 80 4 st257 s257 = true := by decide +kernel

theorem impossible_43_67_257 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_67 257 ⊆ P)
    (M : Model false blocked (target a) (take Pair.p43_67.state 257) ((tail P .p43_67).erase 257)) : False := by
  have sd := seed_257_of_67 (by omega) hp E (sub (by decide)) (sub (by decide))
    (sub (by decide)) (sub (by decide))
  have N : Model false blocked (target a) s257 ((tail P .p43_67).erase 257) :=
    cancel_known (z:=4559247) (by omega) E sub sd M (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have no := Core3139Packing.reject_sound (by decide : 0<numerator 18) (by decide : 0<2^18)
    (target_in_interval (p:=18) (a:=a) (by omega)).1 2 80 4 st257 s257 _
    (by decide +kernel) (by decide +kernel) N
  exact Bool.noConfusion (no.symm.trans reject257)

#print axioms seed_257_of_67
#print axioms impossible_43_67_257
end Core3139LeafNo31
