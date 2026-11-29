import AstraCongruenceBase
import AstraLowHeightTwo
import SupportChoices

/-! The shifts of 11, 17 and 47 together use all four powers of 3 in
the residual core of the R8 balance. This restricts the exponent and
identifies the height-two prefix in any support omitting 31. -/
namespace Core3139LeafNo31
open Core3139Rows Core3139SeedRows Core3139ExponentCover Core3139AstraCongruence
open Core3139LowFrontier Core3139LowSeed Core3139SmallRows

/-- A further support prime congruent to 11 modulo 12 exhausts the
ternary budget. Every even seed has a prime factor congruent to 2 modulo
3 and 1 modulo 4. The only possible such factor is then 17. -/
theorem saturated_height_of_shift {a x : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (hx : x∈P) (ne : x≠11)
    (mx : x%12=11) : a%8 = 4 ∧ 17∣2^a+1 := by
  let B : Finset ℕ := insert x {11,17}
  have sub : B ⊆ P := by
    simpa only [B,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro hx ⟨h11,h17⟩
  have nx : x∉({11,17}:Finset ℕ) := by simp [ne,show x≠17 by omega]
  have val : 81∣(∏ p∈B,(p+1)) := by
    rw [show (∏ p∈B,(p+1)) = (x+1)*216 by
      dsimp only [B]; rw [Finset.prod_insert nx]; rfl]
    obtain ⟨k,hk⟩ : 3∣x+1 := by omega
    exact ⟨8*k,by rw [hk]; ring⟩
  have even : a%2=0 := by
    by_contra h
    have odd : Odd a := ⟨a/2,by omega⟩
    have div : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    exact Core3139Ternary.ternary_budget hp E sub (mul_dvd_mul div val)
  have smod : ((2:ℕ)^a+1)%3=2 := by
    rw [show a=2*(a/2) by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨p,pr,ps,pm⟩ := prime_two_mod_three smod
  have p2 : p≠2 := by
    intro he; subst p
    have := dvd_pow_self 2 ha.ne'
    omega
  have mem := seed_member hp E pr p2 (outside_core pr pm) ps
  have inTriple : p∈B := by
    by_contra no
    apply Core3139Ternary.ternary_budget hp E (Finset.insert_subset mem sub)
    rw [Finset.prod_insert no]
    have dv : 3∣p+1 := by omega
    exact (mul_dvd_mul dv val).mul_left _
  have psq : p∣(2^(a/2))^(2^1)+1 := by
    simpa only [pow_one,←pow_mul,show a/2*2=a by omega] using ps
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt pr p2 psq
  norm_num at hk
  have e : p=17 := by
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at inTriple
    omega
  rw [e] at ps
  have periodic : (2:ℕ)^a ≡ 2^(a%8) [MOD 17] := by
    calc
      (2:ℕ)^a = 2^(a%8) * (2^8)^(a/8) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%8) * 1^(a/8) [MOD 17] :=
        ((by decide : (2:ℕ)^8 ≡ 1 [MOD 17]).pow (a/8)).mul_left _
      _ = _ := by simp
  have tab : ∀ i : Fin 8, (2^i.val+1)%17=0 → i.val=4 := by decide
  have rem := periodic.add_right 1
  change (2^a+1)%17 = (2^(a%8)+1)%17 at rem
  exact ⟨tab ⟨_,Nat.mod_lt _ (by decide)⟩ (rem.symm.trans (Nat.mod_eq_zero_of_dvd ps)),ps⟩

theorem saturated_height {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h47 : 47∈P) :
    a%8 = 4 ∧ 17∣2^a+1 :=
  saturated_height_of_shift ha hp E h11 h17 h47 (by decide) (by decide)

/-- The occurrence of 67 reserves its prime factor 17, excluding all
additional shift donors congruent to 11 modulo 12, including 1667. -/
theorem no_donor_class_of_67 {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h67 : 67∈P) :
    ∀ x∈P, x%12=11 → x=11 := by
  intro x hx mx
  by_contra ne
  have sd := (saturated_height_of_shift ha hp E h11 h17 hx ne mx).2
  have hd := (by decide : 17∣67+1).trans (Finset.dvd_prod_of_mem (fun p:ℕ => p+1) h67)
  exact Core3139LowSeedSquares.no_square (fun p h => (hp p h).1) E
    (by decide : Nat.Prime 17) (by decide) (by decide) (mul_dvd_mul (sd.mul_right _) hd)

/-- No height or interval hypotheses are needed once these three small
support primes are known. In particular, the pair (47,67) is impossible. -/
theorem no_67_of_47 {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h47 : 47∈P) :
    ∀ q∈P, ¬17∣q+1 := by
  intro q hq hd
  have sd := (saturated_height ha hp E h11 h17 h47).2
  apply Core3139LowSeedSquares.no_square (fun p h => (hp p h).1) E
    (by decide : Nat.Prime 17) (by decide) (by decide)
  exact mul_dvd_mul (sd.mul_right _) (hd.trans (Finset.dvd_prod_of_mem (fun p:ℕ => p+1) hq))

/-- If 47 occurs without 31, the genuine balance realizes the height-two
row with ordered prefix 7,11,13,43,47 and seed 17 reserved. -/
theorem height_leaf_of_47 {a : ℕ} {P : Finset ℕ} (ha : 81≤a) (hp : admissible P)
    (E : Balance a P) (h31 : 31∉P) (h47 : 47∈P) :
    Core3139Prefix.Model false Row.height2.forbidden (target a)
      (after Row.height2.state [7,11,13,43,47])
      (remainder (P\Row.height2.block) [7,11,13,43,47]) := by
  have h11 := Core3139Mandatory.eleven_mem (by omega) hp E
  have hs := (Core3139SupportChoices.forced_choices (by omega) hp E).1
  have h17 : 17∈P := by tauto
  have ht := (saturated_height (by omega) hp E h11 h17 h47).1
  have M := Row.model (r:=.height2) (by omega) hp E ht
  obtain ⟨lo,hi⟩ := target_in_interval (p:=70) (a:=a) (by omega)
  obtain ⟨path,mem,hh⟩ := height2_prefix lo hi M
  apply advance M
  have m47 : 47∈P\Row.height2.block := Finset.mem_sdiff.mpr ⟨h47,by decide⟩
  have n31 : 31∉P\Row.height2.block := fun h => h31 (Finset.mem_sdiff.mp h).1
  simp only [height2Paths,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals try exact hh
  all_goals simp only [Prefix,Finset.mem_erase] at hh
  all_goals first | tauto | omega | skip
  obtain ⟨_,_,_,_,_,_,_,_,_,least,_⟩ := hh
  have bound := least 47 (by simp [m47])
  omega

end Core3139LeafNo31
