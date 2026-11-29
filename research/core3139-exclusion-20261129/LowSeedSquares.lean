import SeedRows

/-!
Repeated odd demand in a squarefree support rules out two families of
low-height exponents for the R8 core. The prime-shift balance is from
@jakubkrcmar's R8 reduction. The odd-multiple progression argument is the
one used in the existing shift sieve.
-/
namespace Core3139LowSeedSquares
open Core3139Rows

private theorem prime_member {a p : ℕ} {P : Finset ℕ}
    (hp : ∀ q∈P,q.Prime) (E : Balance a P) (pr : p.Prime)
    (h2 : p≠2) (hD : ¬p∣D)
    (hd : p∣(2^a+1)*2^21*(∏ q∈P,(q+1))) : p∈P := by
  unfold Balance at E
  rw [E] at hd
  rcases pr.dvd_mul.mp hd with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
    · exact (hD h).elim
  · obtain ⟨q,hq,h⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq)).mp h]

/-- A square of an odd prime outside the residual core cannot divide the
entire demand. The matching ordinary prime occurs only once in the support. -/
theorem no_square {a p : ℕ} {P : Finset ℕ} (hp : ∀ q∈P,q.Prime)
    (E : Balance a P) (pr : p.Prime) (h2 : p≠2) (hD : ¬p∣D) :
    ¬p*p∣(2^a+1)*2^21*(∏ q∈P,(q+1)) := by
  intro hd
  have mem := prime_member hp E pr h2 hD ((dvd_mul_right p p).trans hd)
  unfold Balance at E
  rw [E, ← Finset.mul_prod_erase P (fun v : ℕ => v) mem, mul_left_comm] at hd
  have one := Nat.dvd_of_mul_dvd_mul_left pr.pos hd
  rcases pr.dvd_mul.mp one with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
    · exact hD h
  · obtain ⟨q,hq,h⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq pr
      (hp q (Finset.mem_of_mem_erase hq))).mp h).symm

private theorem square_shift {a m k p q : ℕ} {P : Finset ℕ}
    (hp : ∀ q∈P,q.Prime) (E : Balance a P) (ha : a=m*k) (hk : Odd k)
    (pq : q.Prime) (q2 : q≠2) (qD : ¬q∣D) (qs : q∣2^m+1)
    (pp : p.Prime) (p2 : p≠2) (pD : ¬p∣D) (sq : p*p∣q+1) : False := by
  have seed : 2^m+1 ∣ (2:ℕ)^a+1 := by
    rw [ha,pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^m) 1
  have mem := prime_member hp E pq q2 qD (((qs.trans seed).mul_right _).mul_right _)
  exact no_square hp E pp p2 pD
    ((sq.trans (Finset.dvd_prod_of_mem (fun v : ℕ => v+1) mem)).mul_left _)

set_option maxRecDepth 4096 in
/-- Height two with an odd multiplier divisible by three forces 241, whose
shift contains two copies of 11. Height three instead forces 97 and two copies
of 7. No lower bound on the exponent or condition on 31 is necessary. -/
theorem excluded_progressions {a : ℕ} {P : Finset ℕ} (hp : ∀ q∈P,q.Prime)
    (E : Balance a P) (row : a%24=12 ∨ a%48=24) : False := by
  rcases row with h|h
  · exact square_shift (q:=241) (p:=11) hp E (show a=12*(2*(a/24)+1) by omega)
      ⟨a/24,rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact square_shift (q:=97) (p:=7) hp E (show a=24*(2*(a/48)+1) by omega)
      ⟨a/48,rfl⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

/-- If a prime square already divides the seed at exponent m, every odd
multiple of m is excluded by squarefreeness of the residual support. -/
theorem no_square_seed {a m k p : ℕ} {P : Finset ℕ} (hp : ∀ q∈P,q.Prime)
    (E : Balance a P) (ha : a=m*k) (hk : Odd k) (pp : p.Prime)
    (p2 : p≠2) (pD : ¬p∣D) (sq : p*p∣2^m+1) : False := by
  have seed : 2^m+1 ∣ (2:ℕ)^a+1 := by
    rw [ha,pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^m) 1
  exact no_square hp E pp p2 pD (((sq.trans seed).mul_right _).mul_right _)

set_option maxRecDepth 4096 in
/-- At heights two and three the odd part of the exponent is respectively
coprime to the forced seed prime 17 or 257. -/
theorem excluded_seed_multiples {a : ℕ} {P : Finset ℕ} (hp : ∀ q∈P,q.Prime)
    (E : Balance a P) (row : a%136=68 ∨ a%4112=2056) : False := by
  rcases row with h|h
  · exact no_square_seed (p:=17) hp E (show a=68*(2*(a/136)+1) by omega)
      ⟨a/136,rfl⟩ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact no_square_seed (p:=257) hp E (show a=2056*(2*(a/4112)+1) by omega)
      ⟨a/4112,rfl⟩ (by decide) (by decide) (by decide) (by decide +kernel)

end Core3139LowSeedSquares
