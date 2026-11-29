import No31NextThree

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139Candidates Core3139AstraCongruence

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem no_seed17_of_67 {a : ℕ} {P : Finset ℕ} (hp : admissible P) (E : Balance a P)
    (h67 : 67∈P) : ¬17∣2^a+1 := by
  intro d17
  have d := (by decide : 17∣67+1).trans (Finset.dvd_prod_of_mem (fun q:ℕ => q+1) h67)
  exact Core3139LowSeedSquares.no_square (fun q h => (hp q h).1) E (by decide : Nat.Prime 17)
    (by decide) (by decide) (mul_dvd_mul (d17.mul_right _) d)

/-- Once 67 has used the available 17, any third distinct support prime
congruent to 2 modulo 3 exhausts the ternary budget and must divide the seed. -/
theorem seed_of_67_third_two_mod_three {a x : ℕ} {P : Finset ℕ}
    (ha : 0<a) (hp : admissible P) (E : Balance a P)
    (h11 : 11∈P) (h17 : 17∈P) (h67 : 67∈P) (hx : x∈P)
    (n11 : x≠11) (n17 : x≠17) (mx : x%3=2) : x∣2^a+1 := by
  let B : Finset ℕ := {x,11,17}
  have sub : B⊆P := by
    simp only [B,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hx,h11,h17⟩
  have full : 81∣∏ p∈B,(p+1) := by
    have bx : x∉({11,17}:Finset ℕ) := by simp [n11,n17]
    rw [show (∏ p∈B,(p+1))=(x+1)*216 by dsimp only [B]; rw [Finset.prod_insert bx]; rfl]
    obtain ⟨k,hk⟩ : 3∣x+1 := by omega
    exact ⟨8*k,by rw [hk]; ring⟩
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
  have p17 : p≠17 := fun e => no_seed17_of_67 hp E h67 (e ▸ hd)
  have e : p=x := by simp only [B,Finset.mem_insert,Finset.mem_singleton] at small; omega
  exact e ▸ hd

private theorem seed_period (a m p : ℕ) (h : (2:ℕ)^m ≡ 1 [MOD p]) :
    (2^a+1)%p = (2^(a%m)+1)%p := by
  have eq : (2:ℕ)^a ≡ 2^(a%m) [MOD p] := by
    calc
      (2:ℕ)^a = 2^(a%m) * (2^m)^(a/m) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%m) * 1^(a/m) [MOD p] := (h.pow (a/m)).mul_left _
      _ = _ := by simp
  exact eq.add_right 1

/-- The orders of 2 at 401 and 761 force the seed to contain 17 and 5,
respectively. Neither is available in a support containing 67. -/
theorem no_401_or_761_of_67 {a q : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h67 : 67∈P) (hq : q∈P)
    (h : q=401 ∨ q=761) : False := by
  have sd := seed_of_67_third_two_mod_three ha hp E h11 h17 h67 hq (by omega) (by omega) (by omega)
  rcases h with rfl|rfl
  · have tab : ∀ r : Fin 200, (2^r.val+1)%401=0 → r.val=100 := by decide +kernel
    have r := tab ⟨a%200,Nat.mod_lt _ (by decide)⟩
      ((seed_period a 200 401 (by decide +kernel)).symm.trans (Nat.mod_eq_zero_of_dvd sd))
    change a%200=100 at r
    apply no_seed17_of_67 hp E h67
    apply Nat.dvd_of_mod_eq_zero
    rw [seed_period a 8 17 (by decide),show a%8=4 by omega]
    decide
  · have tab : ∀ r : Fin 380, (2^r.val+1)%761=0 → r.val=190 := by decide +kernel
    have r := tab ⟨a%380,Nat.mod_lt _ (by decide)⟩
      ((seed_period a 380 761 (by decide +kernel)).symm.trans (Nat.mod_eq_zero_of_dvd sd))
    change a%380=190 at r
    have d5 : 5∣2^a+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [seed_period a 4 5 (by decide),show a%4=2 by omega]
      decide
    have m5 := seed_member hp E (by decide : Nat.Prime 5) (by decide) (by decide) d5
    exact (hp 5 m5).2.2 (by decide)

#print axioms seed_of_67_third_two_mod_three
#print axioms no_401_or_761_of_67
end Core3139LeafNo31
