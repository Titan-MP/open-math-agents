import LowSeedSquares

/-! The odd-multiple seed sieve for the fixed R8 core, using the upstream
residual balance and the squarefreeness argument in LowSeedSquares. -/
namespace Core3139LowSeedFives
open Core3139Rows Core3139SeedRows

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

private theorem seed_mem {a m k q : ℕ} {P : Finset ℕ}
    (hp : ∀ r∈P,r.Prime) (E : Balance a P) (ha : a=m*k) (hk : Odd k)
    (pr : q.Prime) (h2 : q≠2) (hD : ¬q∣D) (hs : q∣2^m+1) : q∈P := by
  have seed : 2^m+1 ∣ (2:ℕ)^a+1 := by
    rw [ha,pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^m) 1
  exact prime_member hp E pr h2 hD (((hs.trans seed).mul_right _).mul_right _)

private theorem shift {a q r : ℕ} {P : Finset ℕ}
    (hp : ∀ q∈P,q.Prime) (E : Balance a P) (hr : r∈P)
    (pr : q.Prime) (h2 : q≠2) (hD : ¬q∣D) (hs : q∣r+1) : q∈P :=
  prime_member hp E pr h2 hD
    ((hs.trans (Finset.dvd_prod_of_mem (fun v : ℕ => v+1) hr)).mul_left _)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- The residual balance rules out odd multiples of 20 or 40. The former
force the spent prime 19, the latter force two different shifts containing 17. -/
theorem excluded_fives {a : ℕ} {P : Finset ℕ}
    (hp : ∀ q∈P,q.Prime) (E : Balance a P) (n19 : 19∉P)
    (row : a%40=20 ∨ a%80=40) : False := by
  rcases row with h|h
  · have h0 := seed_mem (q:=61681) hp E (show a=20*(2*(a/40)+1) by omega)
      ⟨a/40,rfl⟩ (by norm_num1) (by decide) (by decide) (by decide)
    have h1 := shift (q:=30841) hp E h0 (by norm_num1) (by decide) (by decide) (by decide)
    have h2 := shift (q:=2203) hp E h1 (by norm_num1) (by decide) (by decide) (by decide)
    exact n19 (shift hp E h2 (by decide) (by decide) (by decide) (by decide))
  · have h0 := seed_mem (q:=4278255361) hp E (show a=40*(2*(a/80)+1) by omega)
      ⟨a/80,rfl⟩ (by norm_num1) (by decide) (by decide) (by decide +kernel)
    have h1 := shift (q:=2139127681) hp E h0 (by norm_num1) (by decide) (by decide) (by decide)
    have hx := shift (q:=10589741) hp E h1 (by norm_num1) (by decide) (by decide) (by decide)
    have hy := shift (q:=101) hp E h1 (by norm_num1) (by decide) (by decide) (by decide)
    have both : ({10589741,101} : Finset ℕ) ⊆ P :=
      Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
    have dvd := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) both
    have square : 17*17 ∣ ∏ q∈({10589741,101} : Finset ℕ),(q+1) := by decide +kernel
    exact Core3139LowSeedSquares.no_square hp E (by decide : Nat.Prime 17)
      (by decide) (by decide) ((square.trans dvd).mul_left _)

end Core3139LowSeedFives
