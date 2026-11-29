import AstraCongruenceBase

namespace Core3139AstraCongruence
open Core3139Rows Core3139SeedRows Core3139ExponentCover

/-- In fact every other seed prime is 1 modulo 48.  The binary part of the
congruence uses quadratic reciprocity for 2 at a prime congruent to 1 mod 8. -/
theorem height_two_seed_residues {a q : ℕ} {P : Finset ℕ} (ha : 16≤a)
    (height : a%8=4) (hp : admissible P) (E : Balance a P) (pq : q.Prime)
    (dq : q∣2^a+1) : q=17 ∨ q%48=1 := by
  by_cases h17 : q=17
  · exact Or.inl h17
  right
  have nq : q≠2 := by
    intro h; subst q
    have := dvd_pow_self 2 (by omega : a≠0)
    omega
  have hq3 : q%3=1 := by
    have m : q%3≠2 := fun h => h17 (height_two_seed_prime ha height hp E pq dq h)
    have q3 : q≠3 := by
      intro h; subst q
      have := Nat.mod_eq_zero_of_dvd dq
      rw [show a = 2*(a/2) by omega,pow_mul,Nat.add_mod,Nat.pow_mod] at this
      norm_num at this
    have : q%3≠0 := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    omega
  let k := a/4
  have ak : a = k*4 := by dsimp [k]; omega
  have d4 : q∣((2:ℕ)^k)^(2^2)+1 := by simpa [←pow_mul,←ak] using dq
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pq nq d4
  have m8 : q%8=1 := by norm_num at hu; omega
  let _ : Fact q.Prime := ⟨pq⟩
  obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_two_iff nq).mpr (Or.inl m8)
  have dz : q ∣ (z^k).val^(2^3)+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add_one,Nat.cast_pow,ZMod.natCast_val,ZMod.cast_id]
    have hz' := (ZMod.natCast_eq_zero_iff ((2:ℕ)^a+1) q).mpr dq
    push_cast at hz'
    change (z^k)^8+1=0
    rw [show (z^k)^8 = (z^2)^a by rw [←pow_mul,←pow_mul,ak]; congr 1; omega, sq,←hz]
    exact hz'
  obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt pq nq dz
  norm_num at hv
  omega

/-- Each pair (d,q) records a prime q=2 mod 3 dividing 2^(4d)+1. -/
def witnesses : List (ℕ × ℕ) :=
  [(29,59393), (41,13121), (67,75041), (151,2417), (163,2609),
   (181,2897), (197,72497), (227,83537), (233,74561), (271,4337),
   (293,9377), (299,38273), (313,5009), (409,26177), (421,6737),
   (439,49169), (449,14369), (547,8753), (553,8849), (643,10289),
   (653,20897), (659,21089), (757,12113), (811,90833), (823,52673),
   (853,13649), (877,14033), (889,56897), (959,30689), (961,15377),
   (967,15473), (973,62273)]

set_option maxRecDepth 16384 in
private theorem witnesses_checked : witnesses.all (fun w => decide
    (w.2.Prime ∧ w.2 ≠ 17 ∧ w.2 % 3 = 2 ∧ w.2 ∣ 2^(4*w.1)+1)) = true := by
  simp only [witnesses,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals
    apply decide_eq_true
    refine ⟨by norm_num1, by decide, by decide, by decide +kernel⟩

/-- All 32 witness parameters are forbidden divisors of the odd part of a
height-two exponent. The conclusion holds for the original Euler test. -/
theorem height_two_original_sieve {a k : ℕ} {S : Finset ℕ} (ha : 16≤a)
    (ak : a=4*k) (ok : Odd k)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) :
    ∀ w∈witnesses, ¬w.1 ∣ k := by
  obtain ⟨P,hP,B⟩ := residual_of_original (by omega) hp E
  have height : a%8=4 := by obtain ⟨i,hi⟩ := ok; omega
  intro w hw hd
  have check := of_decide_eq_true (List.all_eq_true.mp witnesses_checked w hw)
  obtain ⟨pr,ne,m3,dv⟩ := check
  obtain ⟨j,hj⟩ := hd
  have oj : Odd j := (Nat.odd_mul.mp (hj ▸ ok)).2
  have div := dv.trans (seed_dvd (show a=(4*w.1)*j by rw [ak,hj,Nat.mul_assoc]) oj)
  exact ne (height_two_seed_prime ha height hP B pr div m3)

end Core3139AstraCongruence
