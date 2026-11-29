import AstraCongruenceBase
import SupportChoices

/-! Restrict the odd exponent when 17 is present. This includes the entire
odd branch omitting 31, by the previously certified support choices. -/
namespace Core3139AstraCongruence
open Core3139Rows Core3139SeedRows Core3139ExponentCover Core3139Mandatory
open Core3139Ternary Core3139LowSeedSquares Core3139SupportChoices

private theorem seed_period (a m n : ℕ) (h : 2^n ≡ 1 [MOD m]) :
    ((2:ℕ)^a+1)%m = (2^(a%n)+1)%m := by
  have eq := (((h.pow (a/n)).mul_right (2^(a%n))).add_right 1)
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at eq
  exact eq

private theorem odd_support_donors {a q : ℕ} {P : Finset ℕ} (ha : 16≤a)
    (odd : Odd a) (hp : admissible P) (E : Balance a P) (h17 : 17∈P)
    (mem : q∈P) (hm : q%3=2) : q=11 ∨ q=17 := by
  by_contra! contra
  obtain ⟨q11,q17⟩ := contra
  have h11 := eleven_mem ha hp E
  have sub : ({11,17,q} : Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h11 ⟨h17,mem⟩
  apply ternary_budget hp E sub
  have n11 : (11:ℕ)∉({17,q} : Finset ℕ) := by simp [Ne.symm q11]
  rw [Finset.prod_insert n11,Finset.prod_pair (Ne.symm q17)]
  obtain ⟨x,hx⟩ : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨y,hy⟩ : 3∣q+1 := by omega
  exact ⟨8*x*y,by rw [hx,hy]; ring⟩

/-- With 17 present at an odd exponent, the only possible seed prime
congruent to 2 modulo 3 is 11. After removing 3 and a possible copy of 11, the
remaining seed has residue 1 modulo 3, yielding five classes modulo 30. -/
theorem odd_with_seventeen {a : ℕ} {P : Finset ℕ} (ha : 16≤a)
    (odd : Odd a) (hp : admissible P) (E : Balance a P) (h17 : 17∈P) :
    a%30 ∈ ({1,5,7,13,19} : Finset ℕ) := by
  have h11 := eleven_mem ha hp E
  have sub : ({11,17} : Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h11 h17
  have notNine : ¬9∣(2:ℕ)^a+1 := by
    rintro ⟨k,hk⟩
    apply ternary_budget hp E sub
    exact ⟨8*k,by rw [hk,Finset.prod_pair (by decide : (11:ℕ)≠17)]; ring⟩
  have notTwo : ¬2∣(2:ℕ)^a+1 := by
    have := dvd_pow_self 2 (by omega : a≠0)
    omega
  have parity : a%2=1 := Nat.odd_iff.mp odd
  have notSeventeen : ¬17∣(2:ℕ)^a+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,seed_period a 17 8 (by decide)]
    have table : ∀ j : Fin 8, j.val%2=1 → (2^j.val+1)%17≠0 := by decide
    exact table ⟨a%8,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have mayDonor {q : ℕ} (pr : q.Prime) (dq : q∣2^a+1) (hm : q%3=2) : q=11 := by
    have nq : q≠2 := fun h => notTwo (h ▸ dq)
    have m := seed_member hp E pr nq (outside_core pr hm) dq
    exact (odd_support_donors ha odd hp E h17 m hm).resolve_right
      (fun h => notSeventeen (h ▸ dq))
  have noSquare : ¬11*11∣(2:ℕ)^a+1 := fun h =>
    no_square (fun _ hv => (hp _ hv).1) E (by decide : Nat.Prime 11)
      (by decide) (by decide) ((h.mul_right _).mul_right _)
  let N := (2:ℕ)^a+1
  have check {b : ℕ} (bad : N=b*((N/b))) (res : (N/b)%3=2) :
      11∣N/b := by
    obtain ⟨q,pr,d,h⟩ := prime_two_mod_three res
    have dn : q∣N := by
      calc q ∣ b*(N/b) := d.trans (dvd_mul_left (N/b) b)
           _ = N := bad.symm
    simpa [mayDonor pr dn h] using d
  have rem9 : N%9≠0 := fun e => notNine (Nat.dvd_of_mod_eq_zero e)
  have split : N%9=3 ∨ N%9=6 := by
    have h : 3∣N := by simpa [N] using odd.nat_add_dvd_pow_add_pow 2 1
    omega
  have ruleSix (h : N%9=6) : 11∣N := by
    have d := check (b:=3) (by omega) (by omega)
    calc 11 ∣ 3*(N/3) := d.mul_left 3
         _ = N := by omega
  have ruleThree (h : N%9=3) : ¬11∣N := by
    intro h11N
    have d := check (b:=33) (by omega) (by omega)
    apply noSquare
    change 121∣N
    omega
  have allowed : (N%9=3 ∧ N%11≠0) ∨ (N%9=6 ∧ N%11=0) := by
    rcases split with h | h
    · exact Or.inl ⟨h,fun d => ruleThree h (Nat.dvd_of_mod_eq_zero d)⟩
    · exact Or.inr ⟨h,Nat.mod_eq_zero_of_dvd (ruleSix h)⟩
  have valid : ∀ j : Fin 30, j.val%2=1 →
      (((2^j.val+1)%9=3 ∧ (2^j.val+1)%11≠0) ∨
        ((2^j.val+1)%9=6 ∧ (2^j.val+1)%11=0)) →
      j.val ∈ ({1,5,7,13,19} : Finset ℕ) := by decide
  apply valid ⟨a%30,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  change (((2^(a%30)+1)%9=3 ∧ (2^(a%30)+1)%11≠0) ∨
    ((2^(a%30)+1)%9=6 ∧ (2^(a%30)+1)%11=0))
  rwa [←seed_period a 9 30 (by decide),←seed_period a 11 30 (by decide)]

theorem odd_without_thirty_one_original {a : ℕ} {S : Finset ℕ} (ha : 16≤a)
    (odd : Odd a) (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : Original a S) (n31 : 31∉S) :
    a%30 ∈ ({1,5,7,13,19} : Finset ℕ) := by
  obtain ⟨P,sub,hP,B⟩ := Core3139OriginalMandatory.residual_subset_of_original (by omega) hp E
  have h31 : 31∉P := fun h => n31 (sub h)
  have choices := (forced_choices ha hP B).1
  have h17 : 17∈P := by tauto
  exact odd_with_seventeen ha odd hP B h17

/-- In all other odd classes the ordinary support contains both 13 and 31. -/
theorem odd_forced_pair_original {a : ℕ} {S : Finset ℕ} (ha : 16≤a)
    (odd : Odd a) (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : Original a S) (res : a%30 ∉ ({1,5,7,13,19} : Finset ℕ)) :
    13∈S ∧ 31∈S := by
  obtain ⟨P,sub,hP,B⟩ := Core3139OriginalMandatory.residual_subset_of_original (by omega) hp E
  have n17 : 17∉P := fun hm => res (odd_with_seventeen ha odd hP B hm)
  have choices := (forced_choices ha hP B).1
  have pair : 13∈P ∧ 31∈P := by tauto
  exact ⟨sub pair.1,sub pair.2⟩

end Core3139AstraCongruence
