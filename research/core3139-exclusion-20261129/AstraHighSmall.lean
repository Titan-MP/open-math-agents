import ExponentCoverRows

namespace Core3139HighSmall
open Core3139Rows Core3139SeedRows Core3139ExponentCover

theorem min_exponent {a : ℕ} {P : Finset ℕ} (hp : admissible P) (E : Balance a P) :
    20≤a := by
  by_contra! small
  have h : 2^(a+1)*2∣(2:ℕ)^21 := by
    rw [←pow_succ]
    exact pow_dvd_pow 2 (by omega)
  have d := (h.mul_left (2^a+1)).mul_right (∏ p∈P,(p+1))
  unfold Balance at E
  rw [E,mul_assoc] at d
  have two : 2∣D*(∏ p∈P,p) := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) d
  rcases Nat.prime_two.dvd_mul.mp two with h|h
  · exact (by decide : ¬2∣D) h
  · obtain ⟨p,hm,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    exact (hp p hm).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p hm).1).mp hd).symm

private theorem force {a r : ℕ} {P : Finset ℕ} (hp : admissible P) (E : Balance a P)
    (pr : r.Prime) (np : r≠2) (nd : ¬r∣D)
    (h : r∣(2^a+1)*2^21*(∏ p∈P,(p+1))) : r∈P := by
  unfold Balance at E
  rw [E] at h
  rcases pr.dvd_mul.mp h with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact (np ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
    · exact (nd h).elim
  · obtain ⟨p,hm,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq pr (hp p hm).1).mp hd]

/-- The other factor of the fifth Fermat number leads directly to a spent 5.
This small instance of the Fermat-shift sieve avoids a lower bound on a. -/
theorem no_fifth {a k : ℕ} {P : Finset ℕ} (hk : Odd k) (ha : a=32*k)
    (hp : admissible P) (E : Balance a P) : False := by
  have dv := (by decide : 6700417∣(2:ℕ)^32+1).trans (seed_dvd ha hk)
  have h := force hp E (by norm_num1 : Nat.Prime 6700417) (by decide) (by decide)
    ((dv.mul_right _).mul_right _)
  have shift (p q : ℕ) (hm : p∈P) (pr : q.Prime) (np : q≠2) (nd : ¬q∣D)
      (d : q∣p+1) : q∈P :=
    force hp E pr np nd ((d.trans (Finset.dvd_prod_of_mem (fun r => r+1) hm)).mul_left _)
  have h' := shift 6700417 3350209 h (by norm_num1) (by decide) (by decide) (by decide)
  exact (hp 5 (shift 3350209 5 h' (by decide) (by decide) (by decide) (by decide))).2.2
    (by decide)

end Core3139HighSmall
